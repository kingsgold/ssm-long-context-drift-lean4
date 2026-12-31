"""Independent CPU token recurrence. No dependency on CUDA block construction."""
import math
import numpy as np

LENS = (16384,131072,1048576)
PATHS = ((64,),(32,96),(96,32),(8,),(4,12))
FORMATS = ('bf16','fp16','fp32')


def demand(check, label):
    if not check:
        raise ValueError(label)


def cpu_front(get, ids):
    # NumPy formula, causal 4-tap filter as a sum of shifted projections.
    data = get('embedding.weight')[ids].astype(np.float64)
    def layer(s):
        return get('layers.0.'+s).astype(np.float64)
    h = data / np.sqrt((data*data).mean(axis=1,keepdims=True)+1e-5)
    proj = (h*layer('norm.weight')) @ layer('mixer.in_proj.weight').T
    d = np.logaddexp(proj[:, -24:] + layer('mixer.dt_bias'), 0.)
    a = np.exp(-d * np.exp(layer('mixer.A_log')))
    taps = layer('mixer.conv1d.weight')[:,0]
    tmp = np.broadcast_to(layer('mixer.conv1d.bias'), (len(ids),1792)).copy()
    for lag in range(4):
        tmp[lag:] += proj[:len(ids)-lag,1536:-24] * taps[:,3-lag]
    z = tmp / (1 + np.exp(-tmp))
    return a, z[:,:1536:64]*d, z[:,1536:1664], z[:,1664:]


def cpu_round(y):
    single = y.astype(np.float32)
    # Explicit nearest-even BF16 from binary32. FP16 uses a different library.
    bits = single[0].view(np.uint32)
    kept = (bits + np.uint32(32767) + ((bits >> 16) & 1)) & np.uint32(0xffff0000)
    result = single.astype(np.float64)
    result[0] = kept.view(np.float32)
    result[1] = single[1].astype(np.float16)
    demand(np.isfinite(result).all(), 'nonfinite cast')
    return result


def cold_orbits(a, b, widths, altered=False):
    state = np.zeros((3,24,128))
    collected = {}
    for cycle in range(1,4097):
        was = state.copy()
        pos = 0
        j = 0
        while pos < 256:
            width = widths[j % len(widths)]
            j += 1
            for _ in range(width):
                i = pos + (256 if cycle>1 else 0)
                state = a[i,:,None]*state + b[i]
                pos += 1
            state = cpu_round(state)
        if cycle*256 in LENS:
            collected[cycle*256] = state.copy()
        if cycle > 1 and state.tobytes() == was.tobytes():
            for n in LENS:
                collected.setdefault(n,state.copy())
            break
    if altered:
        collected[16384][0,0,0] += 1
    return collected, cycle


def ideal_states(a,b):
    # Linear map of one steady period, applied by squaring from the true startup.
    z = np.zeros_like(b[0])
    r = np.ones_like(a[0])[:,None]
    u = z.copy()
    for k in range(256):
        z = a[k,:,None]*z + b[k]
        r = a[256+k,:,None]*r
        u = a[256+k,:,None]*u + b[256+k]
    result = {}
    for length in LENS:
        v = z.copy()
        gain, inc = r.copy(),u.copy()
        count = length//256-1
        while count:
            if count & 1:
                v = v*gain+inc
            inc = (1.+gain)*inc
            gain *= gain
            count //= 2
        demand(np.isfinite(v).all(), 'nonfinite ideal')
        result[length] = v
    return result


def judge(gpu, other):
    for length in LENS:
        if not np.array_equal(gpu[length],other[length]):
            i = np.argwhere(gpu[length] != other[length])[0]
            raise ValueError('endpoint mismatch %d: %s' % (length, list(map(int,i))))


def metrics(path, gpu, ref, query):
    rows = []
    for n in LENS:
        for i,fmt in enumerate(FORMATS):
            residual = gpu[n][i]-ref[n]
            state = np.abs(residual).max()
            readout = np.abs(residual @ query).max()
            rows.append([list(path),fmt,n,float(state),float(readout),float(gpu[n][i,0,0])])
    return rows
