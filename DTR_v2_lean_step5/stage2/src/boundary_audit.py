"""Offline replay. Match materialized prompts, visibility and event hashes, without dispatch."""
from design import *
from unittest.mock import patch
import team,review,copy,io,contextlib
from verifier import prepare,source,declaration
from run import derive_att
class Recorded:
    def __init__(self,run,hook=None):
        self.run=run;self.n=0;self.claims=0;self.earliest=None;self.hook=hook
    def batch(self,q,arm,t,requests):
        assert arm==self.run['arm'] and q['id']==self.run['id']
        prev=self.earliest
        files=[read(STEP/q['id']/arm/f'{t}.{i}.json')for i in range(1,5)]
        assert prev is None or min(x['utc_start']for x in files)>=prev
        self.earliest=max(x['utc_end']for x in files)
        self.r=t if arm=='prefix' else t+3
        self.events=self.run['events'][(t-1)*4:t*4];self.s=0
        for j,(rec,p)in enumerate(zip(files,requests)):
            e=self.events[j]
            assert rec['request']==p and rec['request_sha']==sha(p)==e['req_sha']
            assert rec['seat']==j+1==e['seat'] and e['role']==q['assignment']['roles'][j]and e['round']==self.r
            assert 'response_id'not in p and len(p['messages'])==2
            assert rec['model']=='step-5' and p['model']=='step-5' and p['seed']==team.hseed(q,self.r,j+1,repeat(arm))
            assert p['temperature']==0.2 and p['reasoning_effort']=='low'and p['max_tokens']==4096
            text=p['messages'][1]['content']
            assert text.startswith('Target\n'+declaration(q)+'\n') and q['src_name']not in text
            assert p['messages'][0]['content']==team.template(OPTIONS)
            assert (team.R3_RULE in text)==(self.r==3)
            assert not re.search(r'\b(?:r?on[01234]|r?off[024]|placebo|prefix arm|targeted reset)\b',text,re.I)
            msg=text.split('New messages from other seats\n',1)[1].split('Verified facts of your own (local proofs)\n',1)[0]
            if arm=='prefix' or branch(arm).startswith('off') or t==1:
                assert msg=='empty\n'and e['peer_cards']==0
                if arm!='prefix' and branch(arm).startswith('off'):
                    assert all(int(x[1])<=3 for x in e['public_in'])
                    assert all(int(x[1])<=3 or int(x[-1])==j+1 for x in e['visible_in'])
            else:
                assert all(('Seat '+str(i)+'\n')in msg for i in range(1,5) if i!=j+1)and e['peer_cards']==3
            if arm!='prefix' and j+1 in self.run['reset']:
                assert all(int(x[1])>=4 or x in e['public_in'] for x in e['visible_in'])
            self.n+=1
        return files
    def verify(self,q,body,visible=None,side=None):
        r=self.events[self.s]['lemma' if side else 'full']
        assert r is not None
        if r['ok']:
            j=prepare(q,body,visible,side)
            assert r['items']==j['items'] and r['source_sha']==sha(source(j))
            self.claims+=1
        if self.hook:self.hook(q,self.run['arm'],self.r,self.s+1,body,visible,side,r)
        return copy.deepcopy(r)
def replay(q,run,hook=None):
    receiver=Recorded(run,hook);real=team.solve
    def intercept(w,q,r,i,*a):
        w.s=i-1
        return real(w,q,r,i,*a)
    def compare(path,obj,**kw):require(read(path)==obj,'replay mismatch '+str(path.relative_to(ROOT)))
    with patch.object(team,'put',compare),patch.object(team,'solve',intercept),contextlib.redirect_stdout(io.StringIO()):
        rebuilt=team.run(q,run['arm'],receiver,receiver,OPTIONS)
    assert receiver.n==12 and rebuilt==run
    return receiver
def schedule(n):
    p=pinned();att=derive_att(p);sel=read(D/'selected.json')
    assert __debug__ and att==read(D/'attempts.json') and [r for r in att if not r['solved']]==sel
    assert 0<=n<=len(sel) and next_case(p['design'],att)is None
    assert len(set((x['id']for x in att)))==len(att)
    return [(x['id'],'prefix')for x in att]+queue(p,sel[:n])
def audit(n,hook=None):
    planned=schedule(n); qs=case_map();dec=read(D/'tip_review.json')
    assert set(planned)=={(f.parent.name,f.stem) for f in (LOG/'runs').glob('*/*.json')}
    assert len(planned)*12==sum(1 for f in STEP.glob('*/*/*.json'))
    assert set(qs)==set(dec)
    results=[];old=None;held=0;origins={};counts=Counter()
    for id,arm in planned:
        q=qs[id];p=team.event_path(q,arm);v=read(p)
        assert v['id']==id and v['arm']==arm and v['config']==OPTIONS
        if arm=='prefix':
            b=read(team.draft_path(q));reviewed=dec[id]
            assert sha(b)==reviewed['sha']
            for i,fg,tp,edited in review.cases(id,b):
                h=reviewed['seats'][i-1]
                assert h['fact_sha']==sha(fg) and h['tip_sha']==sha(tp) and h['delivered_sha']==sha(edited)
                assert (h['choice']=='W')==(i in reviewed['withhold']) and h['rationale']
                assert v['events'][7+i]['tip']==('' if h['choice']=='W' else edited)
            origins[id]=team.load_frozen(q)['sha']
            held+=len(reviewed['withhold'])
        else:
            slot=read(D/'plan.json')['design']['slots'][q['assignment']['slot']-1]
            assert v['reset']==slot['masks'][branch(arm)] and len(v['reset'])==int(arm[-1])
            assert repeat(arm)==(arm in slot['replay'])
            if branch(arm).startswith('off'):counts['off_inputs']+=12
        assert v['origin']==origins[id]
        rec=replay(q,v,hook)
        first=read(STEP/id/arm/'1.1.json')['utc_start']
        assert old is None or first>=old
        old=rec.earliest
        results.append(dict(id=id,arm=arm,origin=v['origin'],requests=rec.n,checks=rec.claims,run_sha=fhash(p)))
    assert len(set(origins.values()))==len(dec)
    return dict(ok=True,runs=len(results),requests=12*len(results),matched=12*len(results),
        accepted=sum(x['checks']for x in results),snapshots=len(dec),snapshot_bindings=len(planned),
        r3_reviews=4*len(dec),tips_withheld=held,off_inputs=counts['off_inputs'],off_new_cards=0,
        cross_arm_violations=0,origins=origins,items=results)
