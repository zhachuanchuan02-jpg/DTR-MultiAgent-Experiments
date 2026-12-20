"""No network. Recreate each submitted input from disk without any response reuse online.
Independent clean checking of successful Lean proofs is in clean_audit.py.
"""
from pathlib import Path
from unittest.mock import patch
import copy,re,sys
import team
from common import *
from verifier import prepare,source
from pilot import selected
from budget import STEP
class Recorded:
    def __init__(self,run):
        self.run=run;self.n=0;self.claims=0;self.earliest=None
    def batch(self,q,arm,t,requests):
        require(arm==self.run['arm'] and q['id']==self.run['id'],'foreign input')
        prev=self.earliest
        files=[read(STEP/q['id']/arm/f'{t}.{i}.json') for i in range(1,5)]
        require(prev is None or min(x['utc_start'] for x in files)>=prev,'barrier violation')
        self.earliest=max(x['utc_end'] for x in files)
        self.r=t if arm=='prefix' else t+3
        self.events=self.run['events'][(t-1)*4:t*4]
        self.s=0
        for j,(rec,p) in enumerate(zip(files,requests)):
            require(rec['request']==p and rec['request_sha']==sha(p)==self.events[j]['req_sha'],'payload changed')
            require(rec['seat']==j+1 and self.events[j]['seat']==j+1,'seat mismatch')
            require('response_id' not in p and len(p['messages'])==2,'persistent context')
            require(rec['model']=='step-5' and p['model']=='step-5' and p['seed']==team.hseed(q,self.r,j+1),'wrong model/seed')
            require(p['temperature']==0.2 and p['reasoning_effort']=='low' and p['max_tokens']==4096,'configuration drift')
            require((team.R3_RULE in p['messages'][1]['content'])==(self.r==3),'round 3 rule mismatch')
            require(not re.search(r'\b(?:on[024]|off[024]|placebo|prefix arm|targeted reset)\b',canonical(p),re.I),'arm label exposed')
            if arm.startswith('off') or arm!='prefix' and t==1:
                require('New messages from other seats\nempty\n' in p['messages'][1]['content'],'control leakage')
            self.n+=1
        return files
    def verify(self,q,body,visible=None,side=None):
        # Look up by the current solve position, even when an earlier part
        # was omitted. Rebuild protected input closure from visible cards.
        r=self.events[self.s]['lemma' if side else 'full']
        require(r is not None,'unrecorded validation')
        if r['ok']:
            j=prepare(q,body,visible,side)
            require(r['items']==j['items'] and r['source_sha']==sha(source(j)),'proof artifact drift')
            self.claims+=1
        return copy.deepcopy(r)
def audit():
    qs,plan=selected()
    require(all(x.parent.parent.name in plan['calibration'] for x in STEP.glob('*/*/*.json')),'holdout touched')
    origsolve=team.solve
    stats=[]
    def solve(w,q,r,i,*a):
        w.s=i-1
        return origsolve(w,q,r,i,*a)
    def exact(path,obj,**kw): require(read(path)==obj,'replay mismatch '+str(path))
    with patch.object(team,'solve',solve),patch.object(team,'put',exact):
        for q in qs:
            for arm in ['prefix']+plan['arms']:
                p=team.event_path(q,arm)
                if not p.exists():continue
                run=read(p)
                rec=Recorded(run)
                if arm=='prefix':cfg=plan['options'] if q['id']=='M007' else dict(plan['options'],format=2)
                else:cfg=None
                team.run(q,arm,rec,rec,cfg)
                require(rec.n==12,'partial arm')
                stats.append(dict(id=q['id'],arm=arm,origin=run['origin'],requests=rec.n,checks=rec.claims,run_sha=fhash(p)))
    summary=dict(runs=len(stats),requests=sum(x['requests'] for x in stats),claims=sum(x['checks'] for x in stats),origins=len(set(x['origin'] for x in stats)),verified=True)
    put(ROOT/'analysis/inputs_audit.json',dict(**summary,details=stats))
    if summary['runs']==8:
        require(summary['origins']==8 and summary['requests']==96 and all(x['arm']=='prefix' for x in stats),'prefix audit count')
        put(ROOT/'analysis/prefix_inputs.json',dict(**summary,details=stats),locked=True)
    print(summary)
if __name__=='__main__':audit()
