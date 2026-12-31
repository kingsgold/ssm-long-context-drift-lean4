"""Record an incomplete round without promoting numerical or theorem claims."""
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit as a

if __name__=='__main__':
    weight=a.RUNS/sys.argv[1]
    receipt_files=sorted(a.RUNS.glob('*/receipt.json'))
    checked=[a.release(p.parent) for p in receipt_files if a.load(p)['launched']]
    deferred=[p.parent.name for p in receipt_files if not a.load(p)['launched']]
    baseline=a.check()
    plan=a.load(a.ROOT/'plan.json')
    data=a.evidence(weight,['weights_check.py','weights_gpu.py'])
    scope=a.verify_weights(data,plan['model'])
    a.need(a.check()==baseline and len(a.REJECT)>=3,'integrity')
    report=dict(round='r03_pi',all_passed=False,auto_submit=False,utc=a.STAMP,frozen_files=baseline,
                releases=checked,own_residual_sessions=0,weights=scope,lean=a.verify_lean(),negative_controls_rejected=a.REJECT,
                pending=sys.argv[2:],not_submitted=deferred,anchors=a.anchors.check(),partial_only=True)
    dest=a.GATE/'audit_r03_pi.json'
    fresh=a.GATE/('pending-'+a.STAMP+'.json')
    with fresh.open('x') as f:
        json.dump(report,f,indent=2)
        f.write('\n')
    if dest.exists():
        old=a.load(dest)
        a.need(old.get('partial_only') and not old['all_passed'],'cannot replace passed gate')
        saved=a.GATE/('partial-'+old['utc']+'.json')
        with saved.open('xb') as f:
            f.write(dest.read_bytes())
    fresh.replace(dest)
    print('NOT PASSED:',report['pending'])
