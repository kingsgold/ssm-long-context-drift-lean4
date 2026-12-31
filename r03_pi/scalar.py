"""Offline 259-pair certificate. The real-valued reference uses outward integer intervals."""
import ast
import math
from pathlib import Path
import struct

BASE = 1 << 192
LENS = (16384,131072,1048576)


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def interval(x):
    n,d=x.as_integer_ratio()
    return (n*BASE//d,-((-n*BASE)//d))


def add(left,right):
    return left[0]+right[0],left[1]+right[1]


def mul(left,right):
    z=[x*y for x in left for y in right]
    return min(z)//BASE,-((-max(z))//BASE)


def compose(f,g):
    # f after g
    return mul(f[0],g[0]), add(mul(f[0],g[1]),f[1])


def oracle(tokens):
    eye = ((BASE,BASE),(0,0))
    def block(pairs):
        f=eye
        for a,b in pairs:
            f=compose((interval(a),interval(b)),f)
        return f
    initial, period = block(tokens[:256]), block(tokens[256:])
    result = {}
    for n in LENS:
        power = n//256-1
        f, g = initial,period
        while power:
            if power & 1:
                f=compose(g,f)
            g=compose(g,g)
            power >>= 1
        lo,hi=f[1]
        need(hi-lo < (1 << 48),'interval too wide')
        result[n]=(lo,hi)
    return result


def rounded(y,fmt):
    raw=struct.pack('>f',y)
    if fmt=='bf16':
        high,low=struct.unpack('>HH',raw)
        high += low>32768 or (low==32768 and high%2)
        return struct.unpack('>f',struct.pack('>HH',high,0))[0]
    val=struct.unpack('>f',raw)[0]
    if fmt=='fp16':
        return struct.unpack('>e',struct.pack('>e',val))[0]
    need(fmt=='fp32','format')
    return val


def step(x,a,b):
    return a*x+b


def syntax(source):
    tree = ast.parse(source)
    func, = [s for s in tree.body if isinstance(s,ast.FunctionDef) and s.name=='step']
    allowed=ast.parse('def step(x,a,b): return a*x+b').body[0]
    need(ast.dump(func)==ast.dump(allowed),'scalar AST')


def trajectory(x,pairs,widths,fmt):
    k,u,rows=0,0,[]
    for a,b in pairs:
        x=step(x,a,b)
        k+=1
        if k==widths[u]:
            x=rounded(x,fmt)
            k,u=0,(u+1)%len(widths)
        rows.append(x)
    need(k==0 and u==0,'misaligned block period')
    return rows


def compare(original,changed,cut):
    need(original[:cut]==changed[:cut] and original[cut]!=changed[cut],'prefix dependence')


def validate(data,plan):
    need(data['revision']=='ea6060f68a4289e9c06f80effa896629ba519216'
         and data['checkpoint_bytes']==258003104 and data['model']==plan['id'],'checkpoint mismatch')
    need(data['period']==256 and data['checked_prefix']==173 and data['layer']==data['feature']==0,
         'model scope')
    need(len(data['front_max_abs'])==4 and all(0<=m<1e-10 for m in data['front_max_abs']),
         'projection mismatch')
    pairs=data['packet']
    need(len(pairs)==259 and all(0<=a<=1 and math.isfinite(b) for a,b in pairs),'scalar packet')
    # token 0..2 use zero history; 256..258 use the previous period. All later
    # steady packets are repetitions of indices 3..258 with phase preserved.
    tokens=pairs+pairs[3:256]
    truth=oracle(tokens)
    expected = [(w,m,n) for w in plan['schedules'] for n in LENS for m in ('bf16','fp16','fp32')]
    need([(w,m,n) for w,m,n,*_ in data['rows']]==expected,'model coverage')
    need([r[0] for r in data['periods']]==plan['schedules'] and
         all(2<=j==k<=64 for _,j,k in data['periods']),'stabilization')
    need(data['controls']==['perturbed GPU comparison'],'GPU control')
    upper = []
    prefix_rows=0
    for idx,n in enumerate(LENS):
        lo,hi=truth[n]
        need(abs(data['ideal_00'][idx]-lo/BASE)<1e-15,'reference mismatch')
    for widths in plan['schedules']:
        for fmt in ('bf16','fp16','fp32'):
            init=trajectory(0.,tokens[:256],widths,fmt)
            patch=tokens[:173]+[(0.,17.)]*83
            compare(init,trajectory(0.,patch,widths,fmt),173)
            prefix_rows+=173
            x=init[-1]
            for _ in range(63):
                y=trajectory(x,tokens[256:],widths,fmt)[-1]
                if struct.pack('>d',x)==struct.pack('>d',y):
                    break
                x=y
            else:
                raise ValueError('no scalar fixed period')
            for w,m,n,norm,readout,observed in data['rows']:
                if w!=widths or m!=fmt:
                    continue
                need(observed==x,'scalar mismatch')
                lo,hi=truth[n]
                l,h=interval(x)
                err=max(h-lo,hi-l)
                need(math.isfinite(norm) and norm>=err/BASE-1e-14 and math.isfinite(readout)
                     and readout>=0,'invalid norm')
                if n==1048576:
                    upper.append([w,m,(err*10**24+BASE-1)//BASE])
    return dict(upper24=upper,scalar_prefix_rows=prefix_rows,interval_bits=192,
                lengths=list(LENS),replicated_endpoints=len(expected))
