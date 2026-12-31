"""Lightweight independent kernel verification only. No experiment or search."""
import datetime
import os
from pathlib import Path
import re
import subprocess

os.environ.update(LEAN_STACK_SIZE_KB='8192',LEAN_NUM_THREADS='1',LEAN_THREADS='1',MALLOC_ARENA_MAX='1')
base=Path(__file__).resolve().parent
out=base/'kernel_checks'/datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
out.mkdir(parents=True)
(out/'.lake/build/lib/lean').mkdir(parents=True)
print('proof check:',out.name,flush=True)
(out/'lean-toolchain').write_text((base/'lean/lean-toolchain').read_text())
(out/'lakefile.toml').write_text('name = "budget"\nversion = "0.1.0"\ndefaultTargets = ["Budget","Jump","Whole","Cross","Double"]\n\n'
                                  '[[lean_lib]]\nname = "Budget"\n\n[[lean_lib]]\nname = "Jump"\n'
                                  '\n[[lean_lib]]\nname = "Whole"\n\n[[lean_lib]]\nname = "Cross"\n'
                                  '\n[[lean_lib]]\nname = "Double"\n')
mods=['Budget','Jump','Whole','Cross','Double']
os.environ['LEAN_PATH']=str(out/'.lake/build/lib/lean')
for name,folder in zip(mods,['lean','extra','extra','extra','extra'],strict=True):
    proof=base/folder/(name+'.lean')
    (out/proof.name).write_bytes(proof.read_bytes())

def run(cmd,cpu=22,bad=False):
    p=subprocess.run(['taskset','-c',str(cpu)]+cmd,cwd=out,capture_output=True,text=True,timeout=95)
    log=p.stdout+p.stderr
    with (out/'check.log').open('a') as f:
        f.write('taskset -c '+str(cpu)+' '+' '.join(cmd)+'\n'+log)
    if bad:
        if p.returncode!=1 or cmd[-1]+':3:' not in log or 'error' not in log or 'decide' not in log:
            raise ValueError('unverified rejection')
    elif p.returncode:
        raise ValueError('kernel command failed: '+cmd[0])
    return log


if 'version 4.36.0' not in run(['lean','--version']):
    raise ValueError('toolchain')
for name in mods:
    lean=name+'.lean'
    expected=['import '+{'Whole':'Jump','Cross':'Budget'}.get(name,'Init')]
    if re.findall(r'^import .+$',(out/lean).read_text(),re.M)!=expected:
        raise ValueError('imports')
    run(['lean','-j1','-M1024','-s8192','-o','.lake/build/lib/lean/'+name+'.olean',lean])
log=run(['lake','env','leanchecker','-v',*mods],cpu=0)
for name in mods:
    if 'replaying '+name not in log:
        raise ValueError('module not replayed: '+name)
for t,m in [(65,256),(9,2048)]:
    path='Fail'+str(t)+'.lean'
    (out/path).write_text(f'import Budget\nopen Budget\nexample : 2 * loss {m} {t} < den {t} := by decide +kernel\n')
    run(['lake','env','lean','-j1','-s8192','-M1024',path],bad=True)
(out/'Fail85.lean').write_text('import Double\nopen TwoRounds\nexample : staged 85 193 = direct 85 193 := by decide +kernel\n')
run(['lake','env','lean','-j1','-s8192','-M1024','Fail85.lean'],bad=True)
print('light kernel checks passed',flush=True)
