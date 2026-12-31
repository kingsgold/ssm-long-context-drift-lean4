"""Independent midpoint brackets for all staged-vs-direct discrepancies.
Rounding to the coarser lattice can only change when the finer step lands
on the unique downward half-integer. Signed distances are exact integers.
"""
def require(ok,why):
    if not ok:
        raise ValueError(why)


def compare(report):
    for row,(p,t) in zip(report,[(8,64),(11,8)],strict=True):
        h=1<<(p-1)
        scale=1<<(24-p)
        found=[]
        for c in range(1,2*t+1):
            den=1<<(15*c)
            loss=den-32767**c
            # The only place double rounding can differ is within half
            # a binary32 spacing of m-1/2. At equality that midpoint is even.
            for m in range(h+1,2*h+1):
                gap=den-2*m*loss
                require(gap!=0 and 0<m*loss<den,'outside adjacent-cell model')
                if abs(gap)*scale<=den:
                    a=m-int(gap<0)
                    b=m-(m%2)
                    if a!=b:
                        found.append([m,c,a,b])
        require(found==row['double_rounding'],'gap list mismatch')
    require(report[0]['double_rounding']==[[193,85,193,192]] and
            report[1]['double_rounding']==[],'unexpected witness')


def million():
    from fractions import Fraction
    schedule=[[63,1344],[64,14976],[85,64]]
    require(sum(k for _,k in schedule)==16384 and sum(k*w for w,k in schedule)==1048576,'schedule')
    a=Fraction(32767,32768)
    x=y=256
    first=None
    n=l=0
    for width,count in schedule:
        gate=a**width
        for i in range(count):
            old=(x,y)
            x=round(x*gate)
            y=round(Fraction(round(y*gate*65536),65536))
            require(128<=x<=256 and 128<=y<=256,'binade')
            n+=1
            l+=width
            if first is None and x!=y:
                first=[n,l]
            if old==(x,y):
                n+=count-i-1
                l+=(count-i-1)*width
                break
    require((x,y)==(193,192) and first==[16384,1048576],'wrong first difference')
    # Barriers for all schedules with cap 85: both transition maps monotone.
    for m,staged in [(193,False),(192,True)]:
        gate=a**85
        z=round(Fraction(round(m*gate*65536),65536)) if staged else round(m*gate)
        require(m==z,'unstable barrier')
    return dict(schedule=schedule,states_in_256ths=[x,y],first_distinct_write=first[0],
                first_distinct_token=first[1],endpoint_gap='1/256',cap=85)
