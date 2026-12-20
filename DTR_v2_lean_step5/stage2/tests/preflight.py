"""Strictly offline, checks the actual production branch and request format."""
from design import *
from build_pool import build
from inventory import past
from verifier import declaration
from pool import TRIVIAL
import team,desk,spending,transport,csv,sys,subprocess,io,contextlib
from unittest.mock import patch
def validate_pool():
    qs=build(False)
    assert qs==read(D/'pool.json') and len(qs)==108
    assert len(past)==22
    with (D/'pool_manifest.csv').open()as f:rec=list(csv.DictReader(f))
    assert len(rec)==108
    raw=read(D/'FormalMATH_all.json');valid=(D/'Valid.lean').read_text()
    cli=read(A/'static_second.json');s=(ROOT/'lean_env/PoolStatic.lean').read_text()
    assert cli['source_sha']==sha(s) and cli['log_sha']==fhash(LOG/'static_second.log')
    assert not cli['unexpected_axioms'] and cli['returncode']==cli['error_lines']==0
    assert cli['checks_per_problem']==TRIVIAL and cli['questions']==cli['static']==108
    assert s.count('fail_if_success')==864
    clean=lambda s:''.join(s.split())
    for i,(q,t)in enumerate(zip(qs,rec)):
        key=q['id'];name=q['src_name']
        assert int(t['rank_in_domain'])==i%27+1
        assert all(q[k]==v for k,v in t.items() if k!='rank_in_domain')
        if key.startswith('M'):
            z=re.findall(r'^theorem\s+'+re.escape(name)+r'(?=\s)(.*?)\s*:=\s*by\s+sorry\b',valid,re.M|re.S)
            assert len(z)==1 and '.variants.' not in name
            orig=z[0];body=orig.replace('answer(','(')
        else:
            z=raw[int(key[1:])];orig=z['autoformalization']
            assert z['compiler_feedback_bool']and z['source']==q['source']and orig.count('theorem ')==1
            tail=orig.split('theorem '+name,1)[1];assert re.search(r':=\s*by\s*$',tail)
            body=tail.rsplit(':=',1)[0]
        assert sha(orig)==q['raw_sha'] and clean(body)==clean(q['binders']+':'+q['goal'])
        assert sha(declaration(q))==q['decl_sha'] and 'def PoolProp_'+key+' '+q['binders']+' : Prop := ('+q['goal']+')'in s
    return dict(source_matched=108,new=79,reused=29,added=dict(Counter(q['id'][0]for q in qs if q['origin']=='added')),unique_including_calibration=len(qs+past),static_paths=2,failed_single_tactics_per_path=864)
def designcheck(des):
    assert layout(list(qmap().values()))==des
    slots=des['slots'];assert len(slots)==36
    rep=[s for s in slots if s['repeat']];assert len(rep)==12
    entries=[]
    for subset in (slots,rep):
        n=len(subset);assert Counter(x['priority']for x in subset)==Counter({k:n//4 for k in DOM})
        for key in ('seat_order','role_order','role_of_seat'):
            assert all(sorted(s[key])==[1,2,3,4] for s in subset)
            for i in range(4):
                assert set(Counter(s[key][i]for s in subset).values())=={n//4}
            if key!='role_of_seat':
                assert len(Counter(tuple(sorted(s[key][:2])) for s in subset))==6
                assert set(Counter(tuple(sorted(s[key][:2])) for s in subset).values())=={n//6}
                for k in range(1,4):
                    assert set(Counter(j for s in subset for j in s[key][:k]).values())=={n*k//4}
        for x in subset:
            assert sorted(x['arms'])==sorted(ARMS)
            if x['repeat']:assert sorted(x['replay'])==sorted('r'+t for t in ARMS)and x['replay']!=['r'+a for a in x['arms']]
            assert [x['role_of_seat'][j-1]for j in x['seat_order']]==x['role_order']
            for a in x['arms']+x['replay']:
                mask=team.seats({'assignment':dict(mask_order=x['seat_order'])},a)
                assert len(mask)==int(a[-1]) and sorted(mask)==x['masks'][branch(a)]
        entries.append(dict(size=n,half_pair=n//6,exposure=[n*k//4 for k in (1,2,3)],role_and_seat=True))
    assert len({j for d in DOM for j in des['queues'][d]})==108
    for rule in (lambda x:False,lambda x:True,lambda x:x['domain']=='dis',lambda x:x['attempt']%3!=0):
        att=[]
        while (a:=next_case(des,att))is not None:att.append(dict(a,solved=rule(a)))
        assert len(att)==len({x['id']for x in att})<=108
        main=[v for v in att if not v['solved']]
        assert len(main)==36 or len(att)==108
        if len(main)==36:assert len(queue(dict(design=des),main))==384
    return dict(groups=entries,indices=[x['index']for x in rep],arms=len(ARMS),actual_replays=384)
def parsing():
    examples=[('PROOF\nexact a\nPROOF\nby exact b','exact b'),('PROOF\nexact a\nPROOF',''),('PROOF: rfl\n**PROOF**: exact z','exact z'),('PROOF：rfl\n**proof:** by trivial','trivial'),('PROOF\nrfl\nproof: NONE',''),('PROOF\nrfl\nproof: by\n  bad','bad'),('TIP\nPROOF is hard\nPROOF\n  rfl','rfl'),('FACT\nx=y\nJUSTIFY\n  rfl','')]
    for raw,ans in examples:assert team.parse(raw)['proof']==ans,raw
    assert team.parse(examples[1][0])['markers']==['PROOF','PROOF']
    msg=team.template(OPTIONS)
    for part in ('Quantify any variable','unverified new FACT','only one final PROOF','only listed earlier verified IDs','ONE line'):assert part in msg
    return len(examples)
def paths(des):
    class W:
        def verify(self,*args,**kw):return dict(ok=False,error='offline fixture')
    class T:
        def batch(self,q,arm,r,req):
            assert len(req)==4
            for i,b in enumerate(req,1):
                assert b['max_tokens']==4096 and b['reasoning_effort']=='low' and b['temperature']==.2 and b['model']=='step-5'
                text=b['messages'][1]['content']
                assert team.ROLES[q['assignment']['roles'][i-1]-1]in text
                assert ('OLDNOTE'in text)==(r==1 and i not in team.seats(q,arm)) and 'FROZEN'in text
                peers=text.split('New messages from other seats\n')[1].split('Verified facts of your own')[0]
                assert peers.count('TRIALTIP')==(3 if branch(arm).startswith('on')and r>1 else 0)
                assert f'TRIALTIP{i}'not in peers
                assert b['seed']==team.hseed(q,r+3,i,repeat(arm))
            return [dict(request_sha=sha(b),content=f'TIP\nTRIALTIP{i}\nNOTE\nN\nFACT\nNONE\nJUSTIFY\nNONE\nPROOF\nfirst\nPROOF\nlast',finish='stop') for i,b in enumerate(req,1)]
    a=next_case(des,[]);q=derive_q(qmap()[a['id']],a)
    priv=[dict(team.blank(),note='OLDNOTE'+str(j))for j in range(4)]
    board=[team.new_card(j,'FROZEN',None,None)for j in range(1,5)]
    b=dict(q=q,priv=priv,c0=board,solved=False,config=OPTIONS,template=sha(team.template(OPTIONS)),engine=fhash(team.__file__))
    digest=sha(b);items=0
    with patch.object(team,'load_frozen',return_value=dict(body=b,sha=digest)),patch.object(team,'put'),contextlib.redirect_stdout(io.StringIO()):
        for arm in list(ARMS)+['r'+u for u in ARMS]:
            out=team.run(q,arm,W(),T())
            assert len(out['events'])==12 and out['reset']==sorted(team.seats(q,arm))
            assert sha(b)==digest and all(e['action']==sha(['','','last'])for e in out['events'])
            items+=12
    for q0 in qmap().values():
        v=derive_q(q0,dict(a,id=q0['id'],domain=q0['domain']))
        for seat in range(1,5):
            u,_,_=team.fixed_request(v,3,seat,team.blank(),[],[],OPTIONS)
            assert team.R3_RULE in u['messages'][1]['content'] and 'never state, paraphrase' in team.R3_RULE
            assert team.hseed(v,4,seat)!=team.hseed(v,4,seat,True)
    return dict(fake_inputs=items,r3=432,dup_markers=parsing(),immutable=True)
def no_network():
    spending.historic()
    with patch.object(desk,'locked',return_value=True),patch.object(desk,'config',side_effect=AssertionError) as trap:
        for call in (lambda:desk.request({}),lambda:transport.send({},object()),lambda:spending.Guard('suffix').__enter__()):
            try:call()
            except RuntimeError as e:assert 'closed'in str(e)
            else:raise AssertionError()
        trap.assert_not_called()
    try:spending.ok(dict(exposure=spending.Z(270),high=spending.Z(269)),[])
    except spending.BudgetStop:pass
    else:raise AssertionError()
def check():
    assert __debug__
    src=validate_pool();des=layout(list(qmap().values()));status=designcheck(des);unit=paths(des)
    no_network()
    base=read(LOG/'fixtures.json');extra=read(LOG/'fixtures_exact.json')
    assert len(base)==41 and sum(t['expected']for t in base)==10 and all(t['expected']==t['actual']for t in base)
    assert extra['ok'] and extra['nested']==['L23']and extra['private']==['L11'] and not extra['hidden']
    return dict(pool=src,design=status,engine=unit,guard='passed',fixtures=dict(positive=10,negative=31,dependency=True),ok=True)
if __name__=='__main__':
    def hook(event,args):
        if event.startswith('socket.'):raise RuntimeError('offline tests')
    sys.addaudithook(hook)
    print(check())
