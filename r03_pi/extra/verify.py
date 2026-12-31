"""Beyond 2T: verify adjacent price certificates and the endpoints in the IEEE lattice."""
from functools import lru_cache


def insist(ok,why):
    if not ok:
        raise ValueError(why)


@lru_cache(maxsize=500)
def coeff(width):
    return pow(32767,width)


def commit(integer,width,p):
    z=integer*coeff(width)
    e=15*width
    gap=max(0,z.bit_length()-p-e)
    q,r=divmod(z,1<<(e+gap))
    half=1<<(e+gap-1)
    return (q+int(r>half or (r==half and q%2)))<<gap


def physical(h,levels,k):
    remaining=h*(levels+1)-k
    if remaining<=h:
        return remaining
    exponent,offset=divmod(remaining,h)
    return (h+offset)<<(exponent-1)


def check_prices(h,p,entry):
    norm,tail=entry['normal'],entry['subnormal']
    insist(len(norm)==len(tail)==h,'array length')
    for i,c in enumerate(norm+tail):
        x=2*h-i
        insist(isinstance(c,int) and 1<c<=32768,'price range')
        # In units of a downward gap, the exact target after c is strictly
        # between the predecessor and the midpoint. At c-1 it is above the midpoint.
        y=coeff(c-1)*x
        u=1<<(15*(c-1))
        insist(2*y>(2*x-1)*u,'overpriced step')
        insist(2*y*32767<(2*x-1)*(u<<15),'underpriced step')
        insist(y*32767>(x-1)*(u<<15),'skipped threshold')
        insist(commit(x,c-1,p)==x and commit(x,c,p)==x-1,'grid check')
    return 2*h


def check_witness(spec,entry,row):
    p,levels,T=spec
    h=1<<(p-1)
    L,N,C,k=row['length'],row['writes'],row['cap'],row['rank']
    insist(L==N*T and C>=T,'budget')
    prices=entry['normal']*levels + entry['subnormal']
    insist(0<=k<=len(prices) and k<=N,'rank')
    used=N
    for i,c in enumerate(prices[:k]):
        insist(c<=C,'cap')
        used+=c-1
    insist(used<=L,'over budget')
    if k<len(prices):
        insist(prices[k]>C or used+prices[k]-1>L or k==N,'not extremal')
    state=h<<levels
    total=count=0
    for width,copies in row['runs']:
        insist(0<width<=C and copies>0,'invalid width')
        total+=width*copies
        count+=copies
        for _ in range(copies):
            nxt=commit(state,width,p)
            if state==nxt:
                break
            state=nxt
    insist((total,count)==(L,N),'witness cost')
    insist(state==physical(h,levels,k) and row['units']==state,'witness value')


def small_dp(spec,entry):
    # No replacement of a long block by single drops in this reference.
    # Exact attainable states via all positive final widths, tiny schedules only.
    p,levels,t=spec
    h=1<<(p-1)
    records=[]
    for n in (3,5,8):
        L=n*t
        for cap in (t,t*2-1,t*2,3*t,L):
            previous={0:{h<<levels}}
            for step in range(n):
                new={}
                remaining=n-step-1
                for spent,values in previous.items():
                    lo=max(1,L-spent-remaining*cap)
                    hi=min(cap,L-spent-remaining)
                    for c in range(lo,hi+1):
                        dest=new.setdefault(spent+c,set())
                        for x in values:
                            dest.add(commit(x,c,p))
                previous=new
            pred={h<<levels}
            cost=n
            for i,c in enumerate(entry['normal']):
                cost+=c-1
                if c>cap or cost>L or i>=n:
                    break
                pred.add(physical(h,levels,i+1))
            insist(pred==previous[L],'tiny reachable set')
            records.append([n,cap,len(pred)])
    return records
