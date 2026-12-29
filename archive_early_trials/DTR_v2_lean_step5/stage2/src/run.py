"""Only two authorized modes. Evidence jobs use local files only."""
from design import *
import spending,team,desk,sys,subprocess
from verifier import Worker
ATT=D/'attempts.json'; SEL=D/'selected.json'
def derive_att(p):
    att=[]
    while (a:=next_case(p['design'],att)) is not None:
        q=derive_q(qmap()[a['id']],a); dest=team.draft_path(q)
        if not dest.exists():break
        b=read(dest)
        require(b['q']==q and b['config']==OPTIONS and len(b['events'])==12,'bad draft')
        require(read(D/'assign'/(q['id']+'.json'))==a,'bad assignment')
        att.append(dict(a,solved=any(e['verified'] for e in b['events']),draft_sha=sha(b)))
    require(len(att)==len(list((LOG/'prefix_drafts').glob('*.json'))),'nonsequential draft')
    return att
def prefix(g,w):
    p=g.plan;attempts=derive_att(p)
    require(not SEL.exists() and not (D/'tip_review.json').exists(),'prefix sealed')
    while (a:=next_case(p['design'],attempts)):
        q=derive_q(g.qs[a['id']],a)
        put(D/'assign'/(a['id']+'.json'),a,locked=True)
        require(w.static(q).get('type_hash')==q['type_hash'],'static drift')
        print('prefix order',a['attempt'],a['id'],'slot',a['slot'],utctime(),flush=True)
        g.bind(q,'prefix')
        draft=team.run(q,'prefix',w,g,OPTIONS)
        require(len(draft['events'])==12,'missing prefix')
        attempts.append(dict(a,solved=any(e['verified']for e in draft['events']),draft_sha=sha(draft)))
        put(D/'running_order.json',attempts)
        spending.status(g.st,len(g.ledger),'前缀校准后主样本入组')
    require(len(attempts)<=108 and attempts==derive_att(p),'selection drift')
    selected=[x for x in attempts if not x['solved']]
    require(len(selected)<=36 and (len(selected)==36 or len(attempts)==108),'invalid enrollment')
    put(ATT,attempts,locked=True);put(SEL,selected,locked=True)
    g.check('prefix_end')
    spending.status(g.st,len(g.ledger),'前缀完成，离线核查')
    print('PREFIX_COMPLETE',len(attempts),len(selected),utctime(),flush=True)
def gate_checkpoint(n,g):
    cp=ROOT/'checks'/f'checkpoint_{n:02d}.json'
    if not cp.exists():
        g.check('precheck_'+str(n))
        spending.status(g.st,len(g.ledger),f'前 {n} 个题族完成，自动离线复核')
        subprocess.run([sys.executable,'-B','tests/checkpoint.py',str(n)],cwd=ROOT,check=True)
    x=read(cp)
    require(x['ok'] and x['n']==n and x['split']==fhash(D/'split.json'),'no checkpoint pass')
    print('CHECKED',n,utctime(),flush=True)
def suffix(g,w):
    p=g.plan;qs=case_map();att=derive_att(p)
    selected=[a for a in att if not a['solved']]
    require(att==read(ATT) and selected==read(SEL) and next_case(p['design'],att) is None,'sample drift')
    lock=read(D/'replay_lock.json')
    for k,v in lock['pins'].items():require(fhash(ROOT/k)==v,'locked change '+k)
    require(lock['split_sha']==fhash(D/'split.json'),'bad split')
    split=read(D/'split.json')
    require(split['plan']==sha(p) and split['selected']==fhash(SEL),'bad bindings')
    require(split['order']==[list(x)for x in queue(p,selected)],'schedule')
    for n,x in enumerate(selected,1):
        slot=p['design']['slots'][n-1];qid=x['id'];q=qs[qid]
        require(team.load_frozen(q)['sha']==split['snapshots'][qid],'snapshot drift')
        for arm in slot['arms']+slot['replay']:
            path=team.event_path(q,arm)
            if path.exists():
                doc=read(path)
                require(doc['origin']==split['snapshots'][qid] and len(doc['events'])==12 and doc['arm']==arm and doc['id']==qid,'incomplete persisted arm')
                continue
            g.bind(q,arm)
            team.run(q,arm,w,g)
            spending.status(g.st,len(g.ledger),'八臂配对重放')
        if n in (1,9,18,27,36) or n==len(selected):gate_checkpoint(n,g)
    g.check('suffix_end')
    put(STOP,dict(utc=utctime(),stop=True,reason='schedule complete',inference=False),locked=True)
    spending.status(g.st,len(g.ledger),'封账复核，已停发')
    print('DISPATCH_COMPLETE',len(selected),utctime(),flush=True)
def main():
    require(__debug__ and len(sys.argv)==2 and sys.argv[1] in ('prefix','suffix'),'mode')
    phase=sys.argv[1];desk.boundary()
    try:
        with spending.Guard(phase) as g, Worker() as w:
            (prefix if phase=='prefix' else suffix)(g,w)
    except spending.BudgetStop:
        put(STOP,dict(utc=utctime(),stop=True,reason='reserved 270 CNY',inference=False),locked=True)
        spending.status(spending.readout(),len(spending.lines(spending.LEDGER)),'预算保护，已停发')
        print('CONTROLLED_BUDGET_STOP',utctime(),flush=True)
if __name__=='__main__':main()
