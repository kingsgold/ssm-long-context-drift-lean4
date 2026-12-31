"""Standalone cold build for a disposable CPU VM; sources supplied locally by packager."""
import os
from pathlib import Path
import subprocess
import shutil
import tempfile
import requests


def cold_lean(files):
    root = Path(tempfile.mkdtemp(prefix='s09-lean-cold-'))
    base = 'lean-4.36.0-linux'
    archive = root/(base+'.tar.zst')
    link = 'https://github.com/leanprover/lean4/releases/download/v4.36.0/'+archive.name
    with requests.get(link,stream=True,timeout=(12,90)) as response:
        print('S09:stage Lean binary HTTP',response.status_code,flush=True)
        if response.status_code!=200:
            raise RuntimeError('toolchain unavailable')
        with archive.open('wb') as f:
            for buf in response.iter_content(2**20):
                f.write(buf)
    print('S09:stage official binary bytes',archive.stat().st_size,flush=True)
    if shutil.which('zstd'):
        subprocess.run(['tar','--zstd','-xf',archive.name],cwd=root,check=True,timeout=170)
    else:
        import zstandard
        with archive.open('rb') as src, (root/'lean.tar').open('wb') as dest:
            zstandard.ZstdDecompressor().copy_stream(src,dest)
        subprocess.run(['tar','-xf','lean.tar'],cwd=root,check=True,timeout=170)
    toolbin = str((root/base/'bin').resolve())
    env = dict(os.environ,PATH=toolbin+':'+os.environ['PATH'],LEAN_NUM_THREADS='1',LEAN_THREADS='1')
    if 0 not in os.sched_getaffinity(0):
        raise ValueError('CPU 0 unavailable')
    for name,code in files.items():
        (root/name).write_text(code)
    obj = '.lake/build/lib/lean/Budget.olean'
    (root/obj).parent.mkdir(parents=True)
    def check(argv,bad=False):
        cmd=['taskset','-c','0',*argv]
        p=subprocess.run(cmd,cwd=root,env=env,capture_output=True,text=True,timeout=120)
        out=p.stdout+p.stderr
        for line in out.splitlines():
            if any(k in line for k in ('Budget.', 'Jump.', 'version 4.', 'replaying ', 'error:', 'error(')):
                print('S09:lean '+line,flush=True)
        if bad:
            print('S09:negative '+out[:1000].replace('\n',' '),flush=True)
            if p.returncode!=1 or argv[-1]+':3:' not in out or 'error' not in out or 'decide' not in out:
                raise ValueError('wrong rejection')
        elif p.returncode:
            raise RuntimeError('cold lean failure')
        return out
    check(['lean','--version'])
    check(['lake','env','lean','-s8192','-j1','-M1536','-o',obj,'Budget.lean'])
    if 'Jump.lean' in files:
        check(['lake','env','lean','-s8192','-j1','-M1536','-o',
               '.lake/build/lib/lean/Jump.olean','Jump.lean'])
    targets=['Budget','Jump'] if 'Jump.lean' in files else ['Budget']
    output=check(['lake','env','leanchecker','-v']+targets)
    if 'replaying Budget' not in output or ('Jump.lean' in files and 'replaying Jump' not in output):
        raise ValueError('empty replay')
    for m,t in [(128,65),(1024,9)]:
        # Mutate the small-block claim independently in a minimal import.
        path = 'Fail'+str(m)+'.lean'
        (root/path).write_text('import Budget\nopen Budget\nexample : 2 * loss '+
            str(m*2)+' '+str(t)+' < den '+str(t)+' := by decide +kernel\n')
        check(['lake','env','lean','-j1',path],True)
        print('S09:stage rejected',t,flush=True)
    print('S09:stage Lean checked',flush=True)
