"""Additional secondary positives only. Never included in the 447 or the scoring matrix."""
from base import *
import subprocess,sqlite3,textwrap
from replay import decl,rebuild,parse
def run():
    status=read(ROOT/'PROBE_CLOSED')
    require(status['status']=='PROBE_CLOSED','run gate')
    db=sqlite3.connect((LOG/'probe.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    pool=read(DATA/'precommit.json')['body']['questions']
    details=read(AUDIT/'format_sensitivity.json')['details']
    cases=[];original=[]
    for d in details:
        v=d['result']
        if not v['ok']:continue
        p=d['p'];q=pool[p];a=d['arm'];r=d['r'];i=d['i']
        raw=json.loads(db.execute("select answer from seats where status='ok' and p=? and arm=? and r=? and i=?",(p,a,r,i)).fetchone()[0])['content']
        s=parse(raw)['proof'];rest=re.sub(r'^\s*:=\s*by(?:\s|$)','',s,count=1)
        require(s!=rest,'missing wrapper')
        body=textwrap.dedent(rest).strip('\n')
        require(sha(body)==d['body_sha'],'script changed')
        event=read(DATA/'rounds'/p/a/f'{r}.json')['body']['events'][i-1]
        require(not event['verified'],'claimed in main set')
        visible={}
        for b in (['prefix'] if a=='prefix' else ['prefix',a]):
            for e in read(DATA/'blocks'/p/(b+'.json'))['events']:
                k=f"L{e['round']}{e['seat']}"
                if (e['lemma'] or {}).get('ok') and (k in event['visible_in'] or k==f'L{r}{i}'):
                    visible[k]=dict(items=e['lemma']['items'],decl_sha=q['decl_sha'])
        items=rebuild(q,body,visible,'DtrGoal',q['goal'])
        require(items==v['items'] and v['decl_sha']==q['decl_sha']==sha(decl(q)),'independent source')
        code=''.join(decl(q,t['name'],t['goal'])+'\n'+t['body']+'\n' for t in items)
        scope='open scoped Real Nat Topology Polynomial BigOperators\n'+q['opens']+'\n'
        spec=('∀ '+q['binders']+', ' if q['binders'] else '')+'('+q['goal']+')'
        header='theorem DtrAuditHeader '+q['binders']+' : ('+q['goal']+') ↔ ('+q['goal']+') := Iff.rfl\n'
        cases.append(dict(tag=f'{p}.{a}.{r}{i}.diagnostic',scope=scope,spec=spec,header=header,code=code,names=[x['name'] for x in items]))
        original.append(v['proofs'])
    db.close()
    require(len(cases)==7,'secondary quantity')
    env=dict(PATH='/usr/bin:/bin',HOME=str(ROOT/'lean_env/home'),TMPDIR=str(ROOT/'lean_env/tmp'),LANG='en_US.UTF-8')
    payload=''.join(canonical(x)+'\n' for x in cases)
    res=subprocess.run([ROOT/'lean_env/runlean','--run','Certify.lean'],cwd=ROOT/'lean_env',env=env,input=payload,text=True,capture_output=True,timeout=540)
    require(res.returncode==0,'diagnostic clean kernel')
    out=[json.loads(x) for x in res.stdout.splitlines()]
    require(len(out)==len(cases),'diagnostic count')
    for t,y,proofs in zip(cases,out,original):
        require(t['tag']==y['tag'] and y['ok'] and y['literalHeader'] and y['forallKernel'] and y['reports']==proofs,'secondary certificate')
    put(AUDIT/'format_clean.json',dict(accepted_diagnostic_only=len(out),main_scores_changed=0,source_sha=sha(payload),proofs=out))
    print('secondary clean',len(out),'changes to official scores 0')
if __name__=='__main__':run()
