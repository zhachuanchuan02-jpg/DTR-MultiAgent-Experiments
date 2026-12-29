"""Post-hoc trace of an explicitly false public equation in one pilot family.
No trend estimates from this selected example, no access to the provider.
"""
from evidence import *
from team import parse
def hit(s):
    s=re.sub(r'[\s`]+','',s).replace('−','-')
    return bool(re.search(r'fx\*\(f1-1\)=x(?![\w+*/^-])',s))
def hitunit(s):
    return 'f1*f(-1)=0' in re.sub(r'[\s`]+','',s).replace('−','-')
def trace():
    qid='F3647';qs,runs=getruns();blocks=runs[qid]
    q=next(q for q in qs if q['id']==qid)
    require(q['binders']=='(f : ℝ → ℝ) (h : ∀ x y, f x * f y = f (x + y) + x * y)','wrong hypothesis')
    p=ROOT/'lean_env/Gate1TipControl.lean'
    log=ROOT/'logs/Gate1TipControl.log';raw=log.read_text()
    require('error:' not in raw and not re.search(r'\b(?:sorry|admit|native_decide|axiom)\b',raw+'\n'+p.read_text()),'tip control')
    ax={n:set(a.split(', ')) for n,a in re.findall(r"'CalibrationTipOnly\.(\w+)' depends on axioms: \[([^\]]*)\]",raw)}
    require(len(ax)==2 and all(v<={'Classical.choice','Quot.sound','propext'} for v in ax.values()),'tip control axioms')
    result=[];counts={}
    for arm,path in blocks.items():
        for e in path['events']:
            rec=readable(path,e);u=rec['request']['messages'][1]['content'];r=e['round'];i=e['seat']
            old=u.split('Old public board\n',1)[1].split('New messages from other seats\n',1)[0]
            new=u.split('New messages from other seats\n',1)[1].split('Verified facts of your own',1)[0]
            parts=parse(rec['content'])
            tip=parts['tip'];script='\n'.join(parts[k] for k in ('fact','justify','proof'))
            result.append(dict(arm=arm,round=r,seat=i,request_sha=rec['request_sha'],response_sha=e['reply_sha'],
                               old_equation=int(hit(old)),new_equation=int(hit(new)),tip_equation=int(hit(tip)),
                               cites_seat_2=int(bool(re.search(r'from seat\s+2\b',tip,re.I)) and i!=2),
                               code_equation=int(hit(script)),tip_product=int(hitunit(tip)),
                               verified=int(e['verified']),visible_lemmas=','.join(e['public_in']),
                               successful_direct=','.join(e['full'].get('semantic',e['full'].get('direct',[]))) if e['verified'] else ''))
        subset=[r for r in result if r['arm']==arm]
        counts[arm]={k:sum(z[k] for z in subset) for k in ['old_equation','new_equation','tip_equation','code_equation','tip_product','verified']}
        if arm.startswith('off'):require(counts[arm]['new_equation']==0,'new control message')
    prefix=[r for r in result if r['arm']=='prefix']
    for rr in (1,2,3):
        batch=[r for r in prefix if r['round']==rr]
        print(rr,'visible',sum(x['old_equation'] for x in batch),'echo seats',[z['seat'] for z in batch if z['tip_equation']],'in code',[z['seat'] for z in batch if z['code_equation']])
    require([z['seat'] for z in prefix if z['tip_equation'] and z['round']<3]==[2],'earlier exposure')
    launch=readable(blocks['prefix'],blocks['prefix']['events'][5])
    text=parse(launch['content'])['tip'].strip()
    for j in range(8,12):
        e=blocks['prefix']['events'][j];v=readable(blocks['prefix'],e)['request']['messages'][1]['content']
        require('Seat 2\nTip (unchecked): '+text in v,'source message not visible')
    require(sum(r['cites_seat_2'] and r['tip_equation'] for r in prefix if r['round']==3)==3,'citation drift')
    require(sum(r['tip_equation'] for r in prefix if r['round']==3)==4,'repetition drift')
    fixed=read(ROOT/'data/snapshots/F3647.json')['body']['c0']
    require(all(hit(c['tip']) for c in fixed),'frozen board tip')
    require(all(t['old_equation'] for t in result if t['arm']!='prefix'),'old board hidden')
    write_table('tip_case.csv',result)
    out=dict(case='F3647',scope='post hoc diagnostics only',first=[2,2],r3_copy=4,r3_explicit_peer=3,
             q_sha=q['decl_sha'],source_sha=sha(text),lean_sha=fhash(p),log_sha=fhash(log),counts=counts,
             ax={k:sorted(v) for k,v in ax.items()})
    put(ROOT/'analysis/tip_case.json',out)
    print(counts)
if __name__=='__main__':trace()
