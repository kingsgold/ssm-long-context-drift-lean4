"""Colab only: checkpoint tensors, CUDA forward for one Mamba-2 layer, state-only writeback."""
import base64
import json
import os
import zlib
import requests
import torch
import torch.nn.functional as F

torch.set_grad_enabled(False)
torch.set_num_threads(1)
MODEL = 'state-spaces/mamba2-130m'
PIN = 'ea6060f68a4289e9c06f80effa896629ba519216'
BASE = '3a5aea0c25d0fb43cc360e2c2aac82c26e3eed49'


def stage(s):
    print('S09:stage '+s,flush=True)


def get_weights():
    # No model code, pickled Python modules, auth, or tokenizer downloads.
    for rev, fname in ((PIN,'model.safetensors'),(BASE,'pytorch_model.bin')):
        try:
            url = 'https://huggingface.co/'+MODEL+'/resolve/'+rev+'/'+fname
            with requests.get(url, stream=True, timeout=(15,90)) as res:
                stage(fname+' status '+str(res.status_code))
                if not res.ok:
                    continue
                with open(fname,'wb') as f:
                    for block in res.iter_content(2**20):
                        f.write(block)
                        if f.tell() > 600_000_000:
                            raise ValueError('checkpoint size')
            if fname.endswith('safetensors'):
                from safetensors.torch import load_file
                weights = load_file(fname,device='cpu')
            else:
                weights = torch.load(fname,map_location='cpu',weights_only=True)
            return weights,rev,os.stat(fname).st_size
        except Exception as err:
            stage('fetch failure '+type(err).__name__)
    raise RuntimeError('both pinned checkpoint downloads failed')


def front(get,ids):
    def w(s):
        return get('layers.0.'+s).cuda().double()
    emb = get('embedding.weight')[ids].cuda().double()
    h = F.rms_norm(emb,(768,),w('norm.weight'),1e-5)
    v = F.linear(h,w('mixer.in_proj.weight'))
    _, conv, raw = torch.split(v,[1536,1792,24],dim=-1)
    dt = F.softplus(raw+w('mixer.dt_bias'),threshold=50)
    a = torch.exp(-w('mixer.A_log').exp()*dt)
    z = F.conv1d(F.pad(conv.T[None],(3,0)),w('mixer.conv1d.weight'),
                 w('mixer.conv1d.bias'),groups=1792)
    x,b,c = torch.split(F.silu(z[0].T),[1536,128,128],dim=1)
    return a, x.reshape(-1,24,64)[:,:,0]*dt,b,c


def blocks(a,b,pattern):
    # Multiple initial periods only: after the first convolution warmup these repeat.
    ops = []
    pos = 0
    while pos < 512:
        n = pattern[len(ops)%len(pattern)]
        gain = torch.ones((24,1),device='cuda',dtype=torch.float64)
        shift = torch.zeros_like(b[0])
        for k in range(pos,pos+n):
            gain = gain * a[k,:,None]
            shift = shift * a[k,:,None] + b[k]
        ops.append((gain,shift))
        pos += n
    return ops[:len(ops)//2],ops[len(ops)//2:]


def run_gpu(first,normal):
    val = torch.zeros((3,24,128),device='cuda',dtype=torch.float64)
    out = {}
    for j in range(1,4097):
        prev = val
        for gain,bias in (first if j==1 else normal):
            x = (gain*val+bias).float()
            val = torch.stack((x[0].bfloat16().double(),x[1].half().double(),x[2].double()))
        if j*256 in LENS:
            out[j*256] = val.cpu().numpy()
        if j>1 and torch.equal(val.view(torch.int64),prev.view(torch.int64)):
            for length in LENS:
                out.setdefault(length,val.cpu().numpy())
            break
    return out, j


def emit(report):
    packed = base64.b64encode(zlib.compress(json.dumps(report,allow_nan=False,
                                  separators=(',',':')).encode())).decode()
    for j in range(0,len(packed),600):
        print('S09:packet',j//600,packed[j:j+600])
    stage('complete '+str(len(packed)))


def main():
    device = torch.cuda.get_device_name(0)
    stage('CUDA '+device)
    weights,rev,size = get_weights()
    def get(key):
        return weights['backbone.'+key]
    ids = [(1759*i+41) % 50000 for i in range(256)]*2
    stage('loaded '+str(size)+' bytes, projection '+str(tuple(get('layers.0.mixer.in_proj.weight').shape)))
    fields = front(get,ids)
    probe = front(get, ids[:173]+[421]*339)
    for p,q in zip(fields,probe):
        demand(torch.equal(p[:173].view(torch.int64),q[:173].view(torch.int64)), 'future dependence')
    demand(not torch.equal(fields[1][173],probe[1][173]),'ineffective intervention')
    cpu = cpu_front(lambda k:get(k).float().numpy(), ids)
    checks = []
    for g,h in zip(fields,cpu):
        host = g.cpu().numpy()
        checks.append(float(np.max(np.abs(host-h))))
        demand(np.allclose(host,h,rtol=3e-10,atol=3e-11), 'CPU front disagreement')
        demand(np.array_equal(host[3:256],host[259:]), 'periodicity')
    a,x,b,q = fields
    write = x[:,:,None] * b[:,None,:]
    A,B,Q = (u.cpu().numpy() for u in (a,write,q))
    demand(((0<=A)&(A<=1)).all(),'gate range')
    ref = ideal_states(A,B)
    report = dict(model=MODEL,revision=rev,checkpoint_bytes=size,torch=str(torch.__version__),
                  device=device,front_max_abs=checks,period=256,feature=0,layer=0,
                  checked_prefix=173,alpha_bounds=[float(A.min()),float(A.max())],
                  packet=np.stack((A[:259,0],B[:259,0,0]),axis=1).tolist(),rows=[],periods=[],
                  ideal_00=[float(ref[n][0,0]) for n in LENS],controls=[])
    for widths in PATHS:
        stage('CUDA and token check '+str(widths))
        gpu,j = run_gpu(*blocks(a,write,widths))
        cold,k = cold_orbits(A,B,widths)
        judge(gpu,cold)
        if widths == (64,):
            bad = {n:v.copy() for n,v in cold.items()}
            bad[16384][0,0,0] += 1
            try:
                judge(gpu,bad)
            except ValueError:
                report['controls'].append('perturbed GPU comparison')
            demand(report['controls'],'missed fault')
        report['periods'].append([list(widths),j,k])
        report['rows'] += metrics(widths,gpu,ref,Q[-1])
    emit(report)


if __name__ == '__main__':
    main()
