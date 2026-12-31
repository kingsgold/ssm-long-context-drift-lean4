"""Cold offline evidence gate. Run from r03_pi with Python -IBS; no remote job launch."""
import copy
import datetime
import json
from pathlib import Path
import re
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from freeze import check
from unpack import unpack
import scalar
import anchors
from grid_check import check_row,graph,ideal_interval

RUNS=ROOT/'runs'
PARENT=ROOT.parent
STAMP=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
GATE=ROOT/'lead_audit'
GATE.mkdir(exist_ok=True)
CHECK=ROOT/'kernel_checks'/'20261227T232015955007Z'
REJECT=[]


def load(p):
    return json.loads(p.read_text())


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def reject(msg,func,*args):
    try:
        func(*args)
    except ValueError as err:
        need(str(err)==msg,'unexpected rejection: '+str(err))
        REJECT.append(msg)
    else:
        raise ValueError('undetected fault: '+msg)


def release(run):
    r=load(run/'receipt.json')
    if r.get('provider')=='kaggle':
        need(r['name']==run.name and r['private'] and r['auto_submit'] is False and
             r['device'] in ('cpu','t4') and 0<r['timeout']<=1800,'Kaggle configuration')
        report=(run/'wrapper.log').read_text()
        if r['exit']!=0 and re.search(r'Kernel push error: Maximum batch (CPU|GPU|TPU) session count of [0-9]+ reached',report):
            need(r['slug']=='s09-r03-ssm-drift' and not any((run/'output').iterdir()),'ambiguous Kaggle limit')
            return dict(run=run.name,provider='kaggle',job_exit=r['exit'],private=True,
                        stage='capacity',rejected_at_allocation=True,device=r['device'])
        if r['exit']!=0 and '429' in report:
            if r.get('request_phase')=='SaveKernel':
                need(r['rate_limited'] and r['slug']=='s09-r03-ssm-drift' and
                     30<=r['jitter']<=90 and not any((run/'output').iterdir()),'SaveKernel rejection')
                return dict(run=run.name,provider='kaggle',job_exit=r['exit'],private=True,
                            rejected_at_allocation=True,stage='SaveKernel 429',jitter=r['jitter'])
            status=load(sorted(run.glob('status-*.json'))[-1])
            need(status['name']==run.name and status['status'] in ('not_found','absent_from_owned'),
                 'ambiguous Kaggle job')
            return dict(run=run.name,provider='kaggle',job_exit=r['exit'],private=True,
                        stage='429',owned_lookup=status['status'],utc=status['utc'])
        need(r['slug']=='s09-r03-ssm-drift' and 30<=r['jitter']<=90,'Kaggle push contract')
        need(r['exit']==0 and r.get('finished') is True,'Kaggle still pending')
        verdict,=(run/'output').rglob('budget-verdict.json')
        stream,=(run/'output').rglob('budget-events.txt')
        need(load(verdict)==r['verdict'] and stream.read_bytes()==(run/'events.txt').read_bytes(),
             'Kaggle receipt mismatch')
        return dict(run=run.name,provider='kaggle',job_exit=0,finished=True,
                    private=True,device=r['device'],verdict=r['verdict'])
    need(r['name']==run.name and r['launched'] and not r['before']['named_ours'],'session preflight')
    need({'20108','0780','20118'}==set(r['before_all']),'not all accounts checked')
    text=(run/'events.txt').read_text()
    if r['exit']!=0 and ('HTTP 503 while allocating' in text or 'Allocation refused' in text):
        need('stage ' not in text and 'Stopping session' not in text and
             not r['after']['named_ours'],'unexpected allocation')
        return dict(run=run.name,device=r['device'],job_exit=r['exit'],rejected_at_allocation=True,
                    shared_sessions=r['after']['active'],account_usage=r.get('usage_after',[]))
    if r.get('zero_verified') and r['after']['active']==0:
        need("Stopping session '"+run.name+"'" in text,'missing stop event')
        return dict(run=run.name,device=r['device'],job_exit=r['exit'],account_empty=True,
                    account_usage=r.get('usage_after',[]))
    record=load(sorted(run.glob('release-*.json'))[-1])
    need(record['name']==run.name and record['released'] and record['stop_seen']
         and record['status_absent'] and not record['found_by_name'],'release not confirmed')
    need("Stopping session '"+run.name+"'" in text,'missing stop event')
    return dict(run=run.name,device=r['device'],job_exit=r['exit'],named_session_absent=True,
                checked_utc=record['utc'],shared_sessions=len(record['inventory']),
                account_usage=r.get('usage_after',[]))


def evidence(run,parts):
    source='\n'.join((ROOT/f).read_text() for f in parts)
    job=(run/'job.py').read_text()
    receipt=load(run/'receipt.json')
    if receipt.get('provider')=='kaggle' or receipt.get('job') in ('budget','numeric'):
        from kaggle import payload
        separate=receipt.get('proofs')=='separate'
        gpu=receipt['device']=='t4' and receipt.get('provider')=='kaggle'
        source=payload(proofs=not separate,gpu=gpu)
        if receipt.get('job') in ('budget','numeric'):
            source+=(ROOT/'colab_collect.py').read_text()
        target={'grid':'passed','extra':'passed'}
        if gpu:
            target['device']='passed'
        if separate:
            if receipt.get('provider')=='kaggle':
                need(receipt['internet'] is False,'internet-enabled replay')
        else:
            target['lean']='passed'
        need(receipt['verdict']==target,'partial cloud job')
    elif 'cold_lean.py' in parts:
        files={name:(ROOT/'lean'/name).read_text() for name in ('lean-toolchain','lakefile.toml','Budget.lean')}
        source += '\ncold_lean('+repr(files)+')\n'
    need(job==source,'source drift')
    data=unpack(run)
    need(load(run/'results.json')==data,'archive mismatch')
    return data


def regression(math):
    old=PARENT/'lead_audit'
    for r in ['r01','r02']:
        need(load(old/('audit_'+r+'.json'))['all_passed'] is True,'historical gate')
    original=load(PARENT/'r01/witness.json')['long']
    need(len(original)==108 and sorted(original)==sorted(math['historical']),'r01 regression')
    # Fixed multiset: short letters never change rank, long letters each
    # advance up to the first barrier. Compare against the original witnesses.
    multiset=0
    for fmt,t in [('bf16',64),('fp16',8)]:
        price=math[fmt]['fee']
        barrier=next(i for i,a in enumerate(price) if a>3*t//2)
        for n in scalar.LENS:
            values=[float.fromhex(row[5]) for row in original
                    if row[:4]==[0,fmt,[t//2,3*t//2],n]]
            rank=min(barrier,n//(2*t))
            need(values==[1-rank/(2*len(price))],'multiset endpoint')
            multiset+=1
    pts=[]
    for row in load(old/'metrics_r02.json'):
        for mode in ('plain','q4'):
            pts.append([row['model'],row['format'],mode,row['L'],
                        *row[mode]['state'],row[mode]['clipped_components']])
    need(len(pts)==24 and sorted(pts)==sorted(math['historical2']),'r02 regression')
    return dict(r01_long=108,r02_states_and_clip_counts=24,fixed_multiset_matches=multiset)


def cap_jump(fmt,series,h,levels,t):
    # A second certificate that needs only the worst per-step price, not its table.
    L=1048576
    high=series[-1]
    low=series[-2]
    need(low['L']==high['L']==L and low['cap']==2*t-1 and high['cap']==2*t,'adjacent caps')
    need(low['d']<h and low['xmin']>0.5,'barrier broken')
    k=63 if fmt=='bf16' else levels
    d=k*h
    need(d<=L//t and d*(2*t-1)+L//t<=L and high['d']>=d,'coarse reach certificate')
    left,right=ideal_interval(L)
    if fmt=='bf16':
        need(left>2.0**(-k) and high['best36']*256<left*10**36,'relative guarantee')
    else:
        need(right<2.0**(-k) and high['d']==high['best']==d,'normal floor')
    return dict(cap_change=[2*t-1,2*t],guaranteed_binades=k,coarse_rank=d,
                coarse_token_cost=d*(2*t-1)+L//t,verified_best_rank=high['best'])


def verify_math(math):
    rows=0
    summary=[]
    jumps={}
    for fmt,spec in [('bf16',(8,126,64)),('fp16',(11,14,8))]:
        p,levels,t=spec
        item=math[fmt]
        fee=item['fee']
        series=item['curve']
        need(item['checked'][0]==graph(*spec,fee),'transition coverage')
        need(len(fee)==1<<(p-1) and t<min(fee) and max(fee)==2*t,'price range')
        need([(r['L'],r['cap']) for r in series]==[(n,c) for n in scalar.LENS for c in range(t,2*t+1)],
             'cap coverage')
        total=0
        for row in series:
            total+=check_row(spec,fee,row)
            rows+=1
            if row['cap'] in (t,3*t//2,2*t-1,2*t):
                summary.append({**{k:v for k,v in row.items() if k!='runs'},'fmt':fmt})
        need(item['checked'][1]==total,'write coverage')
        jumps[fmt]=cap_jump(fmt,series,1<<(p-1),levels,t)
        # Fully recompute transition, budget and end state checks on altered certificates.
        if fmt=='bf16':
            f=fee.copy()
            f[-1]-=1
            reject('wrong threshold',graph,*spec,f)
            x=copy.deepcopy(series[-1])
            x['runs'][0][1]+=1
            reject('budget mismatch',check_row,spec,fee,x)
            x=copy.deepcopy(series[-1])
            x['upper36'][0]-=1
            reject('wrong bound',check_row,spec,fee,x)
            x=copy.deepcopy(series[-1])
            x['d']-=1
            reject('nonmaximal rank',check_row,spec,fee,x)
    need(len(set(math['controls']))==6,'cloud controls')
    return dict(curves=rows,transition_checks=sum(math[k]['checked'][0] for k in ('bf16','fp16')),
                selected=summary,cap_jump=jumps)


def wide(run,math):
    from extra.verify import check_prices,check_witness
    out,=(run/'output').rglob('extra-results.json')
    info=load(out)
    text=(run/'events.txt').read_text()
    if load(run/'receipt.json').get('proofs')=='separate':
        text+='\n'+(CHECK/'check.log').read_text()
    need('stage extra checked' in text and 'replaying Jump' in text,'jump gate')
    ax=re.search(r"'Jump\.no_discount' depends on axioms: \[([^\]]*)\]",text)
    need(ax and set(ax[1].split(', '))<={'propext','Classical.choice','Quot.sound'},'jump axioms')
    need(info['faults']==['overpriced step','underpriced step','not extremal','witness value'],
         'wide controls')
    result=dict(theorem='Jump.no_discount',extra_controls=info['faults'],checks={})
    for fmt,spec in [('bf16',(8,126,64)),('fp16',(11,14,8))]:
        p,levels,t=spec
        h=1<<(p-1)
        entry=info[fmt]
        need(entry['normal']==math[fmt]['fee'] and entry['cells']==check_prices(h,p,entry),
             'gap tariff mismatch')
        cost=entry['normal']*levels+entry['subnormal']
        need(min(cost)>t and min(entry['subnormal'])>2*t,'minimum toll')
        need(len(entry['dp'])==15 and all(x[2]>=1 for x in entry['dp']),'tiny schedules')
        last=entry['subnormal'][-1]
        expected=[(n,c) for n in scalar.LENS for c in sorted({2*t,2*t+1,64,128,1024,last-1,last,n})
                  if 2*t<=c<=n]
        need([(z['length'],z['cap']) for z in entry['rows']]==expected,'wide coverage')
        for row in entry['rows']:
            check_witness(spec,entry,row)
            if row['cap']==2*t:
                small=next(r for r in math[fmt]['curve'] if r['L']==row['length'] and r['cap']==2*t)
                need(small['d']==row['rank'],'overlap')
        tail=[r for r in entry['rows'] if r['length']==1048576]
        if fmt=='fp16':
            need(tail[-3]['units']==1 and tail[-2]['units']==tail[-1]['units']==0,'zero boundary')
        else:
            need(len(set(row['rank'] for row in tail))==1,'bf16 budget')
        bad=copy.deepcopy(entry)
        bad['subnormal'][-1]+=1
        reject('overpriced step',check_prices,h,p,bad)
        result['checks'][fmt]=dict(tariffs=entry['cells'],dp_slices=len(entry['dp']),
            rows=len(entry['rows']),min_cap_last_step=last,
            minimum_tokens_to_zero_at_million_writes=1048576//t+sum(cost)-len(cost),
            end=[[r['cap'],r['rank'],r['units']] for r in tail])
    return result


def device_gate(run):
    from fractions import Fraction
    report,=(run/'output').rglob('device.json')
    rows=load(report)
    need(len(rows)==2,'device formats')
    for row,(p,t) in zip(rows,[(8,64),(11,8)],strict=True):
        need(row['p']==p and row['count']==(1<<p)*t and row['controls']==2 and row['device'],
             'device checks')
        for m,c,x,y in row['double_rounding']:
            need((1<<(p-1))<m<=1<<p and 1<=c<=2*t and x!=y,'device mismatch record')
            z=m*pow(32767,c)
            den=1<<(15*c)
            a=round(Fraction(z,den))
            b=round(Fraction(round(Fraction(z<<(24-p),den)),1<<(24-p)))
            need((a,b)==(x,y),'unexpected device gap')
    return rows


def verify_weights(data,plan):
    source=(ROOT/'scalar.py').read_text()
    scalar.syntax(source)
    result=scalar.validate(data,plan)
    reject('scalar AST',scalar.syntax,source.replace('return a*x+b','return a*x+b+future[0]'))
    reject('prefix dependence',scalar.compare,[0.,0.,1.],[0.,1.,-1.],2)
    bad=copy.deepcopy(data)
    bad['rows'][0][-1]+=1.
    reject('scalar mismatch',scalar.validate,bad,plan)
    bad=copy.deepcopy(data)
    bad['packet'][253][1]+=1.
    reject('reference mismatch',scalar.validate,bad,plan)
    result.update(device=data['device'],periods=data['periods'],max_front_delta=max(data['front_max_abs']),
                  gpu_cpu_coordinates=len(data['rows'])*24*128)
    return result


def verify_lean(run=None):
    source=(ROOT/'lean/Budget.lean').read_text()
    need(re.findall(r'^import .+$',source,re.M)==['import Init'] and
         not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern)\b',source),'proof scope')
    rec=load(run/'receipt.json') if run else None
    separate=rec is None or rec.get('proofs')=='separate'
    if separate:
        text=(CHECK/'check.log').read_text()
        for mod,directory in [('Budget','lean'),('Jump','extra'),('Whole','extra'),('Cross','extra'),('Double','extra')]:
            raw=(ROOT/directory/(mod+'.lean')).read_text()
            need(raw==(CHECK/(mod+'.lean')).read_text(),'Lean source drift')
            expected=['import '+{'Whole':'Jump','Cross':'Budget'}.get(mod,'Init')]
            need(re.findall(r'^import .+$',raw,re.M)==expected and
                 not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern)\b',raw),'proof scope')
            need((CHECK/'.lake/build/lib/lean'/(mod+'.olean')).stat().st_size>0,'missing olean')
            need('replaying '+mod in text,'missing module replay')
        need('taskset -c 0 lake env leanchecker -v Budget Jump Whole Cross Double' in text and 'version 4.36.0' in text,
             'kernel invocation')
        need('Fail85.lean:3:' in text and 'staged 85 193 = direct 85 193\nis false' in text,
             'double rounding control')
        for t,m in [(65,256),(9,2048)]:
            expect=f'2 * loss {m} {t} < den {t}'
            need(expect in (CHECK/f'Fail{t}.lean').read_text() and
                 f'Fail{t}.lean:3:' in text and expect+'\nis false' in text,'not a mathematical rejection')
    else:
        text=(run/'events.txt').read_text()
        if rec.get('job')=='math':
            need(repr(source) in (run/'job.py').read_text(),'Lean source drift')
        need('version 4.36.0' in text and 'replaying Budget' in text and 'stage Lean checked' in text,
             'cold replay')
        need('stage rejected 65' in text and 'stage rejected 9' in text,'Lean negative controls')
    ax=set()
    names=['bfWall','fpWall','nearest','bf','fp','ranges','exactBudget']
    for name in names:
        match=re.search(r"'Budget\."+name+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
        need(match,'missing axiom list')
        if match.group(1):
            ax.update(match.group(1).split(', '))
    if 'replaying Jump' in text:
        match=re.search(r"'Jump\.no_discount' depends on axioms: \[([^\]]+)\]",text)
        need(match,'jump axioms')
        ax.update(match[1].split(', '))
        names.append('Jump.no_discount')
    if separate:
        match=re.search(r"'Whole\.allCaps' depends on axioms: \[([^\]]+)\]",text)
        need(match,'all caps axioms')
        ax.update(match[1].split(', '))
        names.append('Whole.allCaps')
        for theorem in ('bfBand','fpBand','bfThreshold','fpThreshold'):
            match=re.search(r"'Cross\."+theorem+r"' depends on axioms: \[([^\]]+)\]",text)
            need(match,'million threshold axioms')
            ax.update(match[1].split(', '))
            names.append('Cross.'+theorem)
        for theorem in ('side','counterexample','witness'):
            need("'TwoRounds."+theorem+"' does not depend on any axioms" in text,'double proof')
            names.append('TwoRounds.'+theorem)
    need(ax<={'propext','Classical.choice','Quot.sound'},'proof axioms')
    return dict(checked=names,axioms=sorted(ax),lean='4.36.0',replay='taskset -c 0 lake env leanchecker -v Budget Jump Whole Cross Double' if separate else
                'taskset -c 0 lake env leanchecker -v Budget Jump' if 'replaying Jump' in text
                else 'taskset -c 0 lake env leanchecker -v Budget',
                gate_rejections=[65,9,85] if separate else [65,9],log=str(CHECK.relative_to(ROOT))+'/check.log' if separate else 'cloud')


def run_checks(weight,math):
    before=check()
    plan=load(ROOT/'plan.json')
    need(plan['auto_submit'] is False and plan['lengths']==list(scalar.LENS) and
         plan['decay']==[32767,32768] and plan['drive']==0 and plan['initial']==1,'task contract')
    submissions=[p.parent for p in RUNS.glob('*/receipt.json') if load(p)['launched']]
    need(weight in submissions and math in submissions,'unknown session')
    need(load(weight/'receipt.json')['exit']==0 and load(math/'receipt.json')['exit']==0,
         'failed producer')
    releases=[release(p) for p in sorted(submissions)]
    wd=evidence(weight,['weights_check.py','weights_gpu.py'])
    md=evidence(math,['grid_check.py','historical.py','grid.py','cold_lean.py'])
    passed=dict(round='r03_pi',auto_submit=False,account_scope='only own named sessions',
                releases=releases,own_residual_sessions=0,history=regression(md),anchors=anchors.check(),
                math_provider=load(math/'receipt.json').get('provider','colab'),
                lean=verify_lean(math),reachability=verify_math(md),
                weights=verify_weights(wd,plan['model']),negative_controls_rejected=REJECT,
                cloud_math_negative_controls=md['controls'],frozen_files=before,utc=STAMP)
    if passed['math_provider']=='kaggle' or load(math/'receipt.json').get('job') in ('budget','numeric'):
        passed['unrestricted']=wide(math,md)
    if passed['math_provider']=='kaggle' and load(math/'receipt.json')['device']=='t4':
        from extra.double_check import compare, million
        passed['device']=device_gate(math)
        compare(passed['device'])
        changed=copy.deepcopy(passed['device'])
        changed[0]['double_rounding'].clear()
        reject('gap list mismatch',compare,changed)
        passed['staged_boundary']=million()
        exact=next(row for row in md['bf16']['curve'] if row['cap']==85 and row['L']==1048576)
        need(exact['xmin']==193/256,'exact cap 85 minimum')
    need(before==check() and len(set(REJECT))>=3,'integrity')
    need(all(p.stat().st_size<=8*1024*1024 for p in ROOT.rglob('*') if p.is_file()),'oversized artifact')
    passed['all_passed']=True
    return passed


if __name__=='__main__':
    dest=GATE/'audit_r03_pi.json'
    try:
        result=run_checks(RUNS/sys.argv[1],RUNS/sys.argv[2])
    except Exception as ex:
        fail=dict(round='r03_pi',utc=STAMP,all_passed=False,exception=type(ex).__name__,message=str(ex))
        (GATE/('failed-'+STAMP+'.json')).write_text(json.dumps(fail,indent=2)+'\n')
        raise
    if dest.exists() and load(dest).get('partial_only') is True:
        # Preserve the old NOT PASSED audit verbatim; atomically publish only after all gates.
        history=GATE/('partial-'+load(dest)['utc']+'.json')
        if history.exists():
            need(history.read_bytes()==dest.read_bytes(),'partial history mismatch')
        else:
            with history.open('xb') as f:
                f.write(dest.read_bytes())
        replay=GATE/('replay-'+STAMP+'.json')
        with replay.open('x') as f:
            json.dump(result,f,allow_nan=False,indent=2)
            f.write('\n')
        replay.replace(dest)
    else:
        if dest.exists():
            dest=GATE/('replay-'+STAMP+'.json')
        with dest.open('x') as f:
            json.dump(result,f,allow_nan=False,indent=2)
            f.write('\n')
    print('PASS',dest.name,'controls',len(REJECT),'curves',result['reachability']['curves'])
