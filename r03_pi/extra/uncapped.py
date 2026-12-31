"""Candidate for arbitrary positive widths. Closed-form threshold guesses are
untrusted; verify.py checks every adjacent crossing with dyadic integers."""
import math
from itertools import accumulate,groupby
from bisect import bisect_right
import json
from pathlib import Path


def fees(m):
    return 1+math.floor(math.log1p(-0.5/m)/math.log1p(-1/32768))


def solve_extra(spec):
    p,levels,t = spec
    h=1<<(p-1)
    norm=[fees(m) for m in range(h*2,h,-1)]
    tail=[fees(m) for m in range(h,0,-1)]
    prices=norm*levels+tail
    thresholds=list(accumulate(prices,max))
    paid=[0]+list(accumulate(c-1 for c in prices))
    rows=[]
    for length in (16384,131072,1048576):
        writes=length//t
        for cap in sorted({2*t,2*t+1,64,128,1024,tail[-1]-1,tail[-1],length}):
            if cap<2*t or cap>length:
                continue
            k=min(writes,bisect_right(paid,length-writes)-1,bisect_right(thresholds,cap))
            a,b=divmod(length-writes-paid[k],t-1)
            pad=[t]*a+([b+1] if b else [])+[1]*(writes-k-a-int(bool(b)))
            runs=[[c,len(list(g))] for c,g in groupby(pad+prices[:k])]
            units=(2*h-(k%h))*2**(levels-k//h-1) if k<levels*h else (levels+1)*h-k
            rows.append(dict(length=length,writes=writes,cap=cap,rank=k,units=units,runs=runs))
    return dict(normal=norm,subnormal=tail,rows=rows)


def extra():
    data={}
    for fmt,spec in [('bf16',(8,126,64)),('fp16',(11,14,8))]:
        item=solve_extra(spec)
        item['cells']=check_prices(1<<(spec[0]-1),spec[0],item)
        for row in item['rows']:
            check_witness(spec,item,row)
        item['dp']=small_dp(spec,item)
        data[fmt]=item
    # Faults deliberately affect the previously untested subnormal region.
    bad=dict(data['fp16'])
    faults=[]
    for delta,reason in [(1,'overpriced step'),(-1,'underpriced step')]:
        bad['subnormal']=data['fp16']['subnormal'][:]
        bad['subnormal'][-1]+=delta
        try:
            check_prices(1024,11,bad)
        except ValueError as e:
            insist(str(e)==reason,'unexpected control error')
            faults.append(reason)
        else:
            raise ValueError('bad subnormal price survived')
    for field,reason in [('rank','not extremal'),('units','witness value')]:
        row=dict(data['fp16']['rows'][-1])
        row[field]+=1 if field=='units' else -1
        try:
            check_witness((11,14,8),data['fp16'],row)
        except ValueError as e:
            insist(str(e)==reason,'unexpected rank error')
            faults.append(reason)
        else:
            raise ValueError('forged certificate survived')
    data['faults']=faults
    Path('extra-results.json').write_text(json.dumps(data,separators=(',',':')))
    print('S09:stage extra checked')


if __name__=='__main__':
    extra()
