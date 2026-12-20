"""Offline reserialization of stored, structured STEP answer fields.
A text counts only when the SHA-256 of its exact UTF-8 bytes equals the event's pre-existing
reply_sha AND the independent parser reproduces all board and private state. No billing row,
HTTP response, missing proof or ledger is created. Only format indices and digests are stored.
"""
from recovery_finance import *
import textwrap
from stats_b import errhash,tactics
from itertools import product
MARK=['TIP','NOTE','FACT','JUSTIFY','PROOF']
BOUNDARY=[('\n','\n'),('\n','\n\n'),(': ','\n'),(': ','\n\n'),(':\n','\n'),(':\n','\n\n')]
def forms(txt,is_full=False):
    if not txt:return ['NONE','','N/A','-']
    base=textwrap.dedent(txt).strip('\n')
    items=[txt,base]
    for pref in (['by',':= by'] if is_full else ['by']):
        items.extend([pref+'\n'+textwrap.indent(base,'  '),pref+' '+base,pref+'\n'+base])
    if '\n' in base:
        for pref in (['by',':= by'] if is_full else ['by']):
            for n in (2,4,1,3,6):
                items.append(pref+'\n'+(' '*n)+base)
    return list(dict.fromkeys(items))
def exact(e,mem,q):
    if e['markers']!=MARK:
        return ('','blank') if not e['markers'] and e['reply_sha']==sha('') else None
    txt=mem['last']
    facts=e['lemma_goal']
    if (e['lemma'] or {}).get('ok'):
        just=getcode(e['lemma'],q)
    elif not e['attempted']:just=txt
    else:just=''
    body=txt if e['attempted'] else ''
    if sha([' '.join(t.split()) for t in [facts,just,body]])!=e['action']:
        if not e['verified']:return
        body=getcode(e['full'],q)
        if sha([' '.join(t.split()) for t in [facts,just,body]])!=e['action']:return
    tip=e['tip'];note=mem['note']
    # Only layout and wrapper variants. New mathematical tokens are never proposed.
    for sep_id,(sep,join) in enumerate(BOUNDARY):
        prefix=join.join([MARK[0]+sep+tip,MARK[1]+sep+note,MARK[2]+sep+(facts or 'NONE'),MARK[3]])+sep
        for (u,j),(v,b) in product(enumerate(forms(just)),enumerate(forms(body,True))):
            s=prefix+j+join+MARK[4]+sep+b
            if sha(s)==e['reply_sha']:return s,f'{sep_id}.{u}.{v}'
            if sha(s+'\n')==e['reply_sha']:return s+'\n',f'{sep_id}.{u}.{v}.lf'
def run():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'],'not stopped')
    sel=selection();old={(z['p'],z['arm'],int(z['r']),int(z['seat'])):z for z in csvrows(ANA/'calls.csv') if z['valid']=='1'}
    qmap=read(DATA/'plan.json')['body']['questions'];n=Counter();result=[];jobs=[];full_hash=[]
    for p,a in all_experiments():
        pre=a=='prefix';q=qmap[p]
        if pre:memory=[replay.blank() for _ in S];frozen=[]
        else:
            snapshot=read(DATA/'frozen'/(p+'.json'))['body'];frozen=snapshot['board']
            reset=sel['allocation'][p]['mask_order'][:int(a[-1])]
            memory=[replay.blank() if i in reset else m for i,m in enumerate(snapshot['priv'],1)]
        board=[]
        for r in ([1,2] if pre else [3,4,5]):
            path=folder(p,a)/f'{r}.json'
            if not path.is_file():break
            envelope=read(path);b=envelope['body']
            require(sha(b)==envelope['sha'],'bad barrier')
            for i in S:
                e=b['events'][i-1];mem=b['priv'][i-1];n['checked']+=1
                hit=exact(e,mem,q)
                if not hit:continue
                text,fmt=hit;key=p,a,r,i
                before=memory[i-1]
                peer=[c for c in board if c['seat']!=i] if r>3 and core(a).startswith('on') else []
                msg,visible,public=replay.request(q,r,i,before,board if pre else frozen,peer,a.startswith('rep_'))
                require(sha(msg)==e['req_sha'] and sha(text)==e['reply_sha'],'byte mismatch')
                raw=dict(content=text,finish=e['finish'])
                state,card=replay.reconstruct(q,p,a,r,i,before,board[i-1] if board else None,visible,public,e,raw,jobs)
                require(state==mem and card==b['board'][i-1],'round transformation mismatch')
                proof=replay.parse(text)['proof']
                require(tactics(proof)==e['tactics'] and errhash(e['full'].get('error'),proof)==e['error'],'strategy tags')
                oc=replay.nt(text);ic=sum(replay.nt(m['content']) for m in msg['messages'])
                if key in old:
                    require(oc==int(old[key]['cl100k_output']) and ic==int(old[key]['cl100k_input']) and e['finish']==old[key]['finish'],'visible counts')
                    n['old_export_visible_lengths_checked']+=1
                n[phase(a)]+=1;n['empty']+=int(text=='');n['total_exact']+=1
                result.append(dict(p=p,arm=a,r=r,i=i,reply_sha=e['reply_sha'],layout=fmt,visible_out=oc,visible_in=ic))
            board=b['board'];memory=b['priv']
    table(OUT/'exact_content_index.csv',result)
    require(n['checked']==read(DR/'replay.json')['events'],'truncated scope')
    mask={(t['p'],t['arm'],t['r'],t['i']) for t in result}
    n['sample_with_exact_original_text']=sum(tuple(t['slot'][:4]) in mask for t in rows(DR/'failure_journal.jsonl'))
    put(OUT/'ContentPartial.json',dict(status='PARTIAL',gate=False,**dict(n),hash_bound_positive_jobs=len(jobs),
        evidence=fhash(OUT/'exact_content_index.csv'),source=fhash(Path(__file__)),raw_http_covered=False,unmatched=n['checked']-n['total_exact']))
    print('Offline content checks',dict(n))
if __name__=='__main__':run()
