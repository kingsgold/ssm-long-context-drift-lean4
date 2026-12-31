"""Cold checker: exact IEEE integer lattice, not producer's midpoint search."""
from fractions import Fraction as Q
import math
from functools import lru_cache

def need(cond, message):
    if not cond:
        raise ValueError(message)


@lru_cache(None)
def powgate(c):
    return 32767**c


def rn(n,bits,p):
    # n/2^bits in multiples of the smallest subnormal. Keep p significant bits.
    skip = max(0,n.bit_length()-bits-p)
    quo, rem = divmod(n,1 << (skip+bits))
    mid = 1 << (skip+bits-1)
    return (quo + (rem>mid or (rem==mid and quo&1))) << skip


def value(h,levels,d):
    row, offset = divmod(d,h)
    return (2*h-offset) * (1 << (levels-row)) // 2


def graph(p,levels,t,fee):
    # Every distinct normalized m and every allowed c. The exponent-zero binade
    # and floor exercise the transition to the subnormal grid.
    h = 1<<(p-1)
    need(len(fee)==h,'price length')
    for d in range(h):
        x = 2*h-d
        for c in range(1,2*t+1):
            y = rn(x*powgate(c),15*c,p)
            need(y == x-int(c>=fee[d]), 'wrong threshold')
            need(rn((x<<6)*powgate(c),15*c,p)==(y<<6),'scaling')
            need((2*x*(powgate(c))) % (1<<(15*c))!=0, 'tie')
    for c in range(1,2*t+1):
        need(rn(h*powgate(c),15*c,p) == h,'floor moved')
    return (2*h+1)*2*t


def ideal_interval(length):
    # 640-bit directed interval powering. No transcendental functions.
    B = 1<<640
    lo = hi = B*32767//32768
    need(length.bit_count()==1,'power of two')
    for _ in range(length.bit_length()-1):
        lo, hi = lo*lo//B, (hi*hi+B-1)//B
    return Q(lo,B), Q(hi,B)


def errors(length,xmin):
    lo,hi = ideal_interval(length)
    # Use exact rational endpoints; upper hull of |x-y| is attained at an endpoint.
    need(lo>0 and hi<1,'interval')
    worst = max(1-lo,hi-xmin)
    left = max(xmin-lo,hi-xmin)
    return [math.ceil(v*10**36) for v in (worst,left)]


def check_row(spec, fee, row):
    p, levels, t = spec
    h = 1 << (p-1)
    n = row['L']//t
    c = row['cap']
    need(t <= c <= 2*t and n*t==row['L'],'scope')
    # A second derivation: cumulative number of whole binades payable + residual,
    # bounded by first impassable gate. Also check an actual minimizing schedule.
    q, r = divmod(row['L']-n,sum(fee)-h)
    k = 0
    while k<h and r>=fee[k]-1:
        r -= fee[k]-1
        k += 1
    blocker = next((i for i,v in enumerate(fee) if v>c),h*levels)
    d = row['d']
    need(d==min(q*h+k,blocker,n,h*levels),'nonmaximal rank')
    x = h<<levels
    w = tokens = 0
    for width,count in row['runs']:
        need(1<=width<=c and count>0,'illegal run')
        w += count
        tokens += count*width
        for _ in range(count):
            y = rn(x*powgate(width),width*15,p)
            if y==x:
                break
            x = y
    need((tokens,w)==(row['L'],n),'budget mismatch')
    need(x==value(h,levels,d) and row['xmin']==float(Q(x,h<<levels)), 'wrong endpoint')
    need(row['upper36']==errors(row['L'],Q(x,h<<levels)), 'wrong bound')
    lo, hi = ideal_interval(row['L'])
    best = row['best']
    need(0<=best<=d,'best rank')
    z = Q(value(h,levels,best),h<<levels)
    if best<d:
        need(2*lo>=z+Q(value(h,levels,best+1),h<<levels),'lower neighbor better')
    if best:
        need(2*hi<=z+Q(value(h,levels,best-1),h<<levels),'upper neighbor better')
    need(row['best36']==math.ceil(max(hi-z,z-lo)*10**36),'best error')
    # All intervening ranks cost no more: checked on prefix sums by the caller.
    return w


def verify_curve(spec,summary):
    p, levels, t = spec
    h = 1 << (p-1)
    fee = summary['fee']
    transitions = graph(p,levels,t,fee)
    need(all(t<v<=2*t for v in fee),'threshold range')
    need([(z['L'],z['cap']) for z in summary['curve']] ==
         [(n,c) for n in (16384,131072,1048576) for c in range(t,2*t+1)], 'missing caps')
    return [transitions,sum(check_row(spec,fee,row) for row in summary['curve'])]


def regress():
    # No historical inputs uploaded: regenerate public constant-drive test equations.
    rows = []
    for target in [0,1]:
        for fmt,p,levels in [('bf16',8,126),('fp16',11,14),('fp32',24,126)]:
            one = 1 << (levels+p-1)
            for path in [(1,),(8,),(4,12),(64,),(32,96),(96,32)]:
                x = one*(1-target)
                terms = [(c*15,powgate(c), ((1<<(c*15))-powgate(c))*one*target) for c in path]
                for n in (16384,131072,1048576):
                    steps = n//sum(path)
                    rounds = steps - (last if n!=16384 else 0)
                    for _ in range(rounds):
                        before=x
                        for shift,mul,add in terms:
                            x=rn(x*mul+add,shift,p)
                        if before==x:
                            break
                    last = steps
                    rows.append([target,fmt,list(path),n,steps*len(path),float(Q(x,one)).hex()])
    return rows
