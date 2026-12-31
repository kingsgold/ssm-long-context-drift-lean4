"""Constant-size linkage checks, not a replacement for the broad cloud regression."""
from fractions import Fraction as F
from decimal import Decimal, localcontext
import json
from pathlib import Path

OLD=Path(__file__).resolve().parents[1]


def ensure(cond,why):
    if not cond:
        raise ValueError(why)


def check_walls():
    # Work in units of a downward gap; no enumerative or numerical search.
    for h,t in [(128,64),(1024,8)]:
        a=F(32767,32768)
        ensure(2*h*(1-a**t)<F(1,2)<2*h*(1-a**(t+1)),'unit threshold')
        ensure((h+1)*(1-a**(2*t-1))<F(1,2)<(h+1)*(1-a**(2*t)),'last gap')
        ensure(2*h*(1-a**(2*t))<1,'multiple step')


def anchor():
    old=json.loads((OLD/'r01/witness.json').read_text())['long']
    two=json.loads((OLD/'lead_audit/metrics_r02.json').read_text())
    count=0
    for fmt,t in [('bf16',64),('fp16',8)]:
        for n in (16384,131072,1048576):
            witness=[r for r in old if r[:4]==[0,fmt,[t],n]]
            ensure(len(witness)==1 and witness[0][4]==n//t and float.fromhex(witness[0][5])==1,
                   'historical fixed state')
            second=[r['plain'] for r in two if r['model']=='ssd' and r['format']==fmt and r['L']==n]
            ensure(len(second)==1 and second[0]['state'][0]==1 and second[0]['writes']==n//t,
                   'historical SSD')
            count+=2
    return count


def check():
    check_walls()
    # L=2^20. Twenty directed dyadic squarings, not a token simulation.
    scale=1<<640
    low=high=32767*(scale//32768)
    for _ in range(20):
        low=low*low//scale
        high=-((-high*high)//scale)
    with localcontext() as ctx:
        ctx.prec=180
        ref=(Decimal(32767)/32768)**1048576
        ensure(abs(F(ref)-F(low,scale))<F(1,10**175),'independent ideal')
    ensure(F(1,2**63)<F(low,scale)<=F(high,scale)<F(1,2**14),'target bracketing')
    # These sufficient budgets are intentionally NOT asserted optimal.
    for n,d,t in [(16384,8064,64),(131072,14336,8)]:
        ensure(d<=n and d*(2*t-1)+n<=1048576==n*t,'constructive budget')
    return dict(scope='anchor checks only',historical_coordinates=anchor(),
                ideal_enclosure=[low,high],denominator_bits=640,
                independent_decimal_digits=180,comparisons=['at one','at last gap','no skip','scheduled cost'])


if __name__=='__main__':
    result=check()
    print(result['scope'],result['historical_coordinates'])
