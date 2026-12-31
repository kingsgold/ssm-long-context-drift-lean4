"""One read-only check of one owned Kaggle job. No global list, no session changes."""
import datetime
import json
from pathlib import Path
import re
import subprocess
import sys

cli=Path.home()/'.local/bin/kaggle-wrap'
run=sys.argv[1]
if not re.fullmatch(r'(s09-r03-budget|kg)-[0-9]{14}',run):
    raise ValueError('job name')
home=Path('runs')/run
rec=json.loads((home/'receipt.json').read_text())
slug=rec.get('slug',run)
if slug not in ('s09-r03-ssm-drift','s09-r03-budget-20261227192521'):
    raise ValueError('unrecognized slug')
if rec['name']!=run or rec['provider']!='kaggle':
    raise ValueError('not a Kaggle run')
who=subprocess.run([cli,'whoami'],text=True,capture_output=True,timeout=100,check=True)
user=re.search(r'(?im)^username:\s*([A-Za-z0-9_-]+)\s*$',who.stdout)
if not user:
    raise RuntimeError('cannot identify owner')
res=subprocess.run([cli,'kernels','status',user[1]+'/'+slug],text=True,
                   capture_output=True,timeout=130)
msg=res.stdout+'\n'+res.stderr
state='unknown'
if res.returncode:
    if re.search(r'\b404\b|not found',msg,re.I):
        state='not_found'
    elif '429' in msg:
        state='rate_limited'
    elif '403' in msg or "Permission 'kernels.get' was denied" in msg:
        state='forbidden'
        mine=subprocess.run([cli,'kernels','list','--mine','--search',slug,'--csv'],
                            capture_output=True,text=True,timeout=120)
        if not mine.returncode and slug not in mine.stdout and '429' not in mine.stderr:
            print('owned list: no matching slug')
            state='absent_from_owned'
    else:
        print('diagnostic:',re.sub(r'https?://\S+|\S+@\S+|[a-zA-Z0-9._=-]{24,}', '*',
                    msg.replace(user[1],'[user]'))[-550:])
else:
    for tag in ('complete','running','queued','pending','cancelled','error','failed'):
        if re.search(r'\b'+tag+r'\b',msg,re.I):
            state=tag
            break
stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
data=dict(name=run,slug=slug,status=state,utc=stamp,exit=res.returncode)
with (home/('status-'+stamp+'.json')).open('x') as f:
    json.dump(data,f,indent=2)
print(data)
if state not in ('complete','not_found','absent_from_owned','error','failed','cancelled'):
    sys.exit(1)
