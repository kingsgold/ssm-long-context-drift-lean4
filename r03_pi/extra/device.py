"""Compare CUDA FP64 -> FP32 -> 16-bit stores with exact single and double rounding.
Only normalized positive values in the top binade; no end-to-end model claim.
"""
def check_store(p,t):
    import torch
    import json
    # CPU side: exact integer midpoint tests, both direct and via binary32.
    def nearest(n,s):
        hi,lo=divmod(n,1<<s)
        return hi+int(2*lo>(1<<s) or (2*lo==(1<<s) and hi%2))
    def round32_then_16(m,c):
        scaled=m*pow(32767,c)
        d=15*c
        direct=nearest(scaled,d)
        # In units 1/(2H), the binary32 spacing is 2^(p-24).
        k=24-p
        single=nearest(scaled<<k,d)
        return direct,nearest(single,k),single

    h=1<<(p-1)
    sample=[round32_then_16(m,c) for m in range(h+1,h*2+1) for c in range(1,2*t+1)]
    direct,staged,single=zip(*sample)
    if not torch.cuda.is_available():
        raise RuntimeError('no GPU allocated')
    with torch.no_grad():
        a=torch.tensor(32767/32768,device='cuda',dtype=torch.float64)
        powers=torch.pow(a,torch.arange(1,2*t+1,device='cuda',dtype=torch.float64))
        xs=torch.arange(h+1,2*h+1,device='cuda',dtype=torch.float64)[:,None]/(2*h)
        intermediate=(xs*powers).float()
        output=intermediate.to(torch.bfloat16 if p==8 else torch.float16)
        got32=tuple((intermediate.flatten()*2**24).long().cpu().tolist())
        got16=tuple((output.flatten().float()*(2*h)).long().cpu().tolist())
    def compare(a,b,msg):
        if a!=b:
            i=next(k for k in range(len(a)) if a[k]!=b[k])
            raise ValueError(msg+': first mismatch at '+str(i))
    compare(got32,single,'FP32')
    compare(got16,staged,'16-bit')
    rejected=0
    for original in (got32,got16):
        try:
            compare(original,(original[0]^1,)+original[1:],'flipped')
        except ValueError as e:
            if str(e)!='flipped: first mismatch at 0':
                raise
            rejected+=1
    mismatches=[[h+1+i//(2*t),1+i%(2*t),x,y] for i,(x,y) in enumerate(zip(direct,staged)) if x!=y]
    return dict(p=p,count=len(staged),double_rounding=mismatches,controls=rejected,
                torch=str(torch.__version__),device=torch.cuda.get_device_name(0))


if __name__=='__main__':
    import json
    from pathlib import Path
    verified=[check_store(p,t) for p,t in ((8,64),(11,8))]
    Path('device.json').write_text(json.dumps(verified))
    print('S09:stage device checked')
