"""Candidate: loss thresholds, monotone prefix toll, explicit extremal schedules."""
import base64
from bisect import bisect_left, bisect_right
from decimal import Decimal as Dec,localcontext,ROUND_CEILING
from itertools import accumulate,groupby
import json
import zlib

def solve(p,levels,t):
    h = 2**(p-1)
    vals = [1 << (15*i) for i in range(2*t+1)]
    deficits = [s-32767**i for i,s in enumerate(vals)]
    def threshold(m):
        return next(i for i in range(1,2*t+1) if deficits[i]*m*2>vals[i])
    fee = [threshold(m) for m in range(2*h,h,-1)]
    seq = fee*levels
    bill = [0]+list(accumulate(s-1 for s in seq))
    endpoints = [-Dec(2*h-(i%h))/Dec(h*2**(1+i//h)) for i in range(len(bill))]
    curve = []
    for length in (16384,131072,1048576):
        n = length//t
        ideal = (Dec(32767)/32768)**length
        def up(x):
            return int((x*Dec(10)**36).to_integral_value(rounding=ROUND_CEILING))
        for cap in range(t,2*t+1):
            d = min(n, bisect_right(bill,length-n)-1, bisect_right(fee,cap) if cap<2*t else len(seq))
            x = -endpoints[d]
            stop = bisect_left(endpoints,-ideal,0,d+1)
            best = min({min(stop,d),max(0,stop-1)},key=lambda i:abs(ideal+endpoints[i]))
            # Unspent extra tokens are placed at the START, never as extra writes.
            high, tail = divmod(length-n-bill[d],t-1)
            runs = [[t,high],[1+tail,int(tail>0)],[1,n-d-high-int(tail>0)]]
            runs = [a for a in runs if a[1]]
            runs.extend([k,sum(1 for _ in g)] for k,g in groupby(seq[:d]))
            curve.append(dict(L=length,cap=cap,d=d,xmin=float(x),runs=runs,
                upper36=[up(max(1-ideal,ideal-x)),up(abs(ideal-x))],
                best=best,best36=up(abs(ideal+endpoints[best]))))
    return dict(fee=fee,curve=curve)


def controls(result):
    import copy
    spec = (8,126,64)
    good = result['bf16']
    labels = []
    for label in ['wrong threshold','nonmaximal rank','illegal run','budget mismatch','wrong bound','wrong endpoint']:
        mod = copy.deepcopy(good)
        row = mod['curve'][-1]
        if label=='wrong threshold':
            mod['fee'][17] -= 1
        elif label=='nonmaximal rank':
            row['d'] -= 1
        elif label=='illegal run':
            row['runs'][0][0] = 129
        elif label=='budget mismatch':
            row['runs'][0][1] += 1
        elif label=='wrong bound':
            row['upper36'][0] -= 1
        elif label=='wrong endpoint':
            row['xmin'] = 0.
        try:
            if label=='wrong threshold':
                graph(*spec,mod['fee'])
            else:
                check_row(spec,mod['fee'],row)
        except ValueError as e:
            need(str(e)==label,'negative control wrong cause')
            labels.append(label)
        else:
            raise ValueError('mutation survived')
    return labels


def main():
    result = {}
    for name,spec in [('bf16',(8,126,64)),('fp16',(11,14,8))]:
        print('S09:stage '+name,flush=True)
        with localcontext() as ctx:
            ctx.prec = 180
            entry = solve(*spec)
        entry['checked'] = verify_curve(spec,entry)
        result[name] = entry
    result['controls'] = controls(result)
    print('S09:stage regression',flush=True)
    result['historical'] = regress()
    result['historical2'] = old_points()
    blob = base64.b64encode(zlib.compress(json.dumps(result,separators=(',',':'),
                                               allow_nan=False).encode(),9)).decode()
    for i in range(0,len(blob),600):
        print('S09:packet',i//600,blob[i:i+600])
    print('S09:stage complete '+str(len(blob)),flush=True)


if __name__=='__main__':
    main()
