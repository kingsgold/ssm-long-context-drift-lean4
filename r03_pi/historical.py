"""Synthetic r02 equations, reevaluated independently without trace files."""
from fractions import Fraction as Fr

def old_points():
    rows = []
    for kind in ('ssd','gdn'):
        for fmt, p, unit, c in [('bf16',8,137,64),('fp16',11,28,8)]:
            scale = 2**unit
            def eval_block(v,w):
                gate = Fr(32767,32768)
                for j in range(c):
                    v,w = gate*v, gate*w
                    if kind=='ssd':
                        w += Fr(1,32768)
                    else:
                        i,k,b = ((2,0,2),(1,1,2),(0,2,-2),(1,-1,1))[j%4]
                        correction = (b-i*v-k*w)/131072
                        v,w = v+i*correction, w+k*correction
                return v,w
            lin = []
            for offset, at1, at2 in zip(eval_block(0,0),eval_block(1,0),eval_block(0,1)):
                lin.extend([at1-offset,at2-offset,offset*scale])
            denom = max(f.denominator for f in lin)
            a,b,g,d,e,h = [int(f*denom) for f in lin]
            shift = denom.bit_length()-1
            for mode in ['plain','q4']:
                x,y = scale, -scale//2 if kind=='gdn' else 0
                clip = 0
                def write(n):
                    nonlocal clip
                    def rnd(m,r):
                        l,v = divmod(m,2**r)
                        return l+(v>2**(r-1) or (v==2**(r-1) and l%2==1))
                    q = max(4,abs(n).bit_length()-shift-p)
                    high = rnd(n,shift+q)<<q
                    if mode=='plain':
                        return high
                    span = max(0,abs(high).bit_length()-p-4)
                    lo = rnd(n-high*denom, shift+span)
                    clip += (lo>7 or lo<-8)
                    return high + (max(-8,min(7,lo))<<span)
                for t in range(c,1048577,c):
                    x,y = write(a*x+b*y+g),write(d*x+e*y+h)
                    if t in (16384,131072,1048576):
                        rows.append([kind,fmt,mode,t,x/scale,y/scale,clip])
    return rows
