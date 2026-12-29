"""An offline diagnostic only. Remove one extraneous ':= by' from PROOF, do nothing else.
No replacement submissions, training examples, rescoring, input/output changes or spending."""
from base import *
from replay import parse
from verifier import Worker,prepare
import sqlite3,collections
def run():
    require((ROOT/'PROBE_CLOSED').is_file(),'after close only')
    db=sqlite3.connect((LOG/'probe.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    qs=read(DATA/'precommit.json')['body']['questions']
    work=[];seen=collections.Counter()
    for p,a,r,i,answer in db.execute("select p,arm,r,i,answer from seats where status='ok' order by id"):
        text=parse(json.loads(answer)['content'])['proof']
        match=re.match(r'^\s*:=\s*by(?:\s|$)',text)
        if not match:continue
        path=DATA/'blocks'/p
        body=textwrap_body(text,match.end())
        b=read(path/(a+'.json'))
        got=next(e for e in b['events'] if e['round']==r and e['seat']==i)
        seen['prefix' if a=='prefix' else 'suffix']+=1
        if got['verified']:continue
        source=read(path/'prefix.json')['events']+(b['events'] if a!='prefix' else [])
        visible={}
        for e in source:
            name='L'+str(e['round'])+str(e['seat'])
            if name not in got['visible_in'] and not (e['round']==r and e['seat']==i):continue
            if (e['lemma'] or {}).get('ok'):
                visible[name]=dict(id=name,decl_sha=qs[p]['decl_sha'],items=e['lemma']['items'])
        work.append((p,a,r,i,qs[p],body,visible))
    db.close()
    summary=[];success=collections.Counter()
    if work:
        with Worker() as w:
            for p,a,r,i,q,body,vis in work:
                v=w.verify(q,body,vis)
                if v['ok']:success['prefix' if a=='prefix' else 'suffix']+=1
                summary.append(dict(p=p,arm=a,r=r,i=i,body_sha=sha(body),result=v))
    eligible={(p,a) for p,a,_,_,_,_,_ in work if not read(DATA/'blocks'/p/(a+'.json'))['solved']}
    change=sorted(set((x['p'],x['arm']) for x in summary if x['result']['ok']) & eligible)
    put(AUDIT/'format_sensitivity.json',dict(reason='offline after close, excluded from all primary counts',
        original_wrappers=dict(seen),checked=len(summary),would_pass=dict(success),unsolved_blocks_affected=change,details=summary))
    print('format only',dict(seen),dict(success),'previously unsolved blocks',change)
def textwrap_body(s,n):
    import textwrap
    return textwrap.dedent(s[n:]).strip('\n')
if __name__=='__main__':run()
