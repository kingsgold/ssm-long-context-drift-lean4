"""Pack exactly one self-contained, non-sensitive private CPU verifier job."""
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import random
import time
import fcntl
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
CLI=Path.home()/'.local/bin/kaggle-wrap'
SLUG='s09-r03-ssm-drift'
BACKOFF=[90,180,300]
PROLOGUE="""import builtins, os, json, traceback
from pathlib import Path
destination=Path.cwd()
events=(destination/'budget-events.txt').open('w')
def print(*args,**kwargs):
    s=' '.join(map(str,args))
    if s.startswith('S09:'):
        events.write(s[4:]+'\\n')
        events.flush()
    if not s.startswith('S09:packet'):
        builtins.print(*args,**kwargs)
def run_code(label,source):
    try:
        namespace=dict(__name__='__main__',print=print)
        exec(compile(source,label+'.py','exec'),namespace)
        return 'passed'
    except Exception as e:
        frame=traceback.extract_tb(e.__traceback__)[-1]
        print('S09:failure',label,type(e).__name__,frame.name,frame.lineno,
              str(e)[:160] if isinstance(e,(ValueError,RuntimeError)) else '')
        return 'failed'
"""
EPILOGUE="""events.close()
(destination/'budget-verdict.json').write_text(json.dumps(verdict))
"""


def payload(proofs=True,gpu=False):
    code='\n'.join((ROOT/name).read_text() for name in ['grid_check.py','historical.py','grid.py'])
    files={name:(ROOT/'lean'/name).read_text() for name in ('lean-toolchain','lakefile.toml','Budget.lean')}
    files['Jump.lean']=(ROOT/'extra/Jump.lean').read_text()
    files['lakefile.toml']=files['lakefile.toml'].replace('["Budget"]','["Budget", "Jump"]')+'\n[[lean_lib]]\nname = "Jump"\n'
    extra='\n'.join((ROOT/'extra'/name).read_text() for name in ['verify.py','uncapped.py'])
    device=(ROOT/'extra/device.py').read_text() if gpu else ''
    proof=(ROOT/'cold_lean.py').read_text()+'\ncold_lean('+repr(files)+')\n'
    # Separate interpreters' globals. Preserve both diagnostics even if one leg fails.
    return PROLOGUE+'verdict={}\n'+'verdict["grid"]=run_code("grid",'+repr(code)+')\n'+\
           'verdict["extra"]=run_code("extra",'+repr(extra)+')\n'+\
           ('verdict["device"]=run_code("device",'+repr(device)+')\n' if gpu else '')+\
           ('verdict["lean"]=run_code("lean",'+repr(proof)+')\n' if proofs else '')+EPILOGUE


def main():
    if sys.argv[1:] not in ([],['t4']):
        raise ValueError('expected: no arguments (CPU) or t4 for CUDA write checks')
    accelerator='t4' if sys.argv[1:] else 'cpu'
    lock=(ROOT/'runs'/'kaggle.lock').open('a')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    stamp=datetime.now(timezone.utc).strftime('%Y%m%d%H%M%S')
    slug=SLUG
    home=ROOT/'runs'/('kg-'+stamp)
    out=home/'output'
    out.mkdir(parents=True)
    job=home/'job.py'
    source=payload(proofs=False,gpu=accelerator=='t4')
    compile(source,job.name,'exec')
    job.write_text(source)
    rec={'name':home.name,'slug':slug,'provider':'kaggle','device':accelerator,'private':True,'auto_submit':False,
         'timeout':1100,'launched':True,'internet':False,'proofs':'separate'}
    cmd=[str(CLI),'run','--no-internet','--accelerator',accelerator,'--slug',slug,'--title',slug,
         '--wait','--timeout','1100','--output-dir',str(out),str(job)]
    def save():
        (home/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
    # Count pre-policy rate limits as well, but never reuse their time-based name.
    limited=0
    deadline=0
    for legacy in (ROOT/'runs').glob('s09-r03-budget-*/wrapper.log'):
        if '429' in legacy.read_text():
            limited+=1
            deadline=max(deadline,legacy.stat().st_mtime+BACKOFF[min(limited-1,2)])
    for prev in sorted((ROOT/'runs').glob('kg-*/receipt.json')):
        meta=json.loads(prev.read_text())
        if not meta['launched'] and meta.get('cancelled_before_submit'):
            continue
        if 'exit' not in meta:
            raise RuntimeError('verify previous Kaggle job first')
        if meta.get('rate_limited'):
            limited+=1
            deadline=meta.get('end_time',prev.stat().st_mtime)+BACKOFF[min(limited-1,2)]
        elif meta.get('finished'):
            deadline=limited=0
    jitter=random.SystemRandom().randint(30,90)
    delay=max(0,int(deadline-time.time()+1))
    rec.update(jitter=jitter,backoff_remaining=delay,launched=False)
    save()
    print('Kaggle private',accelerator,slug,home.name,'backoff',delay,'jitter',jitter,flush=True)
    # Enforce the shared rate limit inside the one-shot launcher, before any API call.
    time.sleep(delay+jitter)
    rec.update(launched=True,pushed_at=time.time())
    save()
    with (home/'wrapper.log').open('x') as log:
        proc=subprocess.Popen(cmd,cwd=home,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        for line in proc.stdout:
            # Leave account details and backend URLs out of logs.
            if '429' in line:
                rec['rate_limited']=True
                rec['request_phase']=next((phase for phase in ('SaveKernel','PushKernel','GetKernel','ListKernel','KernelStatus',
                        'GetSession','Upload','push','status','output') if phase.lower() in line.lower()),'unspecified')
                print('Kaggle 429:',rec['request_phase'],flush=True)
            line=re.sub(r'https?://\S+|\S+@\S+|[^ ]+/'+re.escape(slug)+r'\S*|[\w.=+-]{32,}', '[omitted]',line.strip())
            if re.search(r'(?i)status|complete|error|failed|timeout|running|queued|pending|download|limit|refused|invalid',line):
                print(line[:220],file=log,flush=True)
                if not re.search(r'(?i)running|queued|pending',line):
                    print(line[:180],flush=True)
        rec['exit']=proc.wait()
        rec['end_time']=time.time()
    save()
    if rec['exit']!=0:
        sys.exit(rec['exit'])
    verdict,=out.rglob('budget-verdict.json')
    diagnostic,=out.rglob('budget-events.txt')
    rec['verdict']=json.loads(verdict.read_text())
    rec['finished']=True
    save()
    text=diagnostic.read_text()
    with (home/'events.txt').open('x') as f:
        f.write(text)
    print('end state',rec['verdict'],flush=True)
    expected={'grid':'passed','extra':'passed'}
    if accelerator=='t4':
        expected['device']='passed'
    if rec['verdict']!=expected:
        sys.exit(2)


if __name__=='__main__':
    main()
