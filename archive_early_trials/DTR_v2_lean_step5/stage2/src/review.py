"""Blind input for third-round review: no proof status, downstream outcome, or arm identity."""
from design import *
import team,csv,sys
REV=D/'review.tsv';reviewed=D/'tip_review.json'
def drafts():
    paths=sorted((D/'assign').glob('*.json'),key=lambda p:read(p)['attempt'])
    return [(p.stem,read(t))for p in paths if (t:=LOG/'prefix_drafts'/p.name).exists()]
def decisions():
    h={}
    if REV.exists():
        with REV.open()as f:
            for line in csv.reader(f,delimiter='\t'):
                if not line:continue
                id,seat,r,why=line;key=(id,int(seat))
                assert key not in h and seat in '1234' and r in ('K','W')and why
                h[key]=(r,why)
    return h
def cases(id,draft):
    for e in draft['events'][8:]:
        i=e['seat']
        p=team.parse(read(STEP/id/'prefix'/f'3.{i}.json')['content'])
        assert p['fact']==e['lemma_goal']
        yield i,p['fact'],p['tip'],e['tip']
def view(limit=8):
    need=decisions();n=0
    for id,b in drafts():
        for i,fact,tip,edited in cases(id,b):
            if (id,i)in need or not fact or not tip:continue
            if n<limit:print(id,i,fact[:430].replace('\n',' '),'//',tip.replace('\n',' ')[:1250])
            n+=1
    print('review pending',n,'complete drafts',len(drafts()),'decisions',len(need))
def finish():
    assert not any(x.parent.name!='prefix' for x in STEP.glob('*/*/*.json'))
    att=read(D/'attempts.json')
    assert [x['id']for x in att]==[qid for qid,d in drafts()]
    dec=decisions();report={}
    for id,b in drafts():
        seats=[];withhold=[]
        for i,fact,tip,edited in cases(id,b):
            if not fact or not tip:
                v,r='K','无新命题文本' if not fact else '无提示文本'
            else:v,r=dec.pop((id,i))
            if v=='W':withhold.append(i)
            seats.append(dict(seat=i,tip_sha=sha(tip),delivered_sha=sha(edited),fact_sha=sha(fact),choice=v,rationale=r))
        report[id]=dict(sha=sha(b),withhold=withhold,seats=seats)
    assert not dec
    put(reviewed,report,locked=True)
    for id,b in drafts():
        team.commit(b)
    print('saved',len(report),'checks',sum(len(x['seats'])for x in report.values()),'withheld',sum(len(x['withhold'])for x in report.values()))
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='finish':finish()
    else:view(int(sys.argv[1])if len(sys.argv)>1 else 8)
