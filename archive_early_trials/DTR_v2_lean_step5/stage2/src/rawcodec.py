"""A second, line-based reader. Does not import the online parser or solver."""
from pathlib import Path
import re,textwrap,json,hashlib
B=Path(__file__).resolve().parents[1]
def read_json(p):return json.loads(p.read_text())
def digest(text):return hashlib.sha256(text.encode()).hexdigest()
def decode(s):
    fields={k:''for k in ('tip','note','fact','justify','proof')};dest=None;buf=[];markers=[]
    # Delete standalone fence lines before tokenization.
    s=re.sub('(?im)^[ \\t]*'+chr(96)*3+'(?:lean4?|text)?[ \\t]*$','',s).strip()
    for row in s.split('\n'):
        flow=re.match(r'^\s*(?:\*\*)?(tip|fact|note|proof|justify)(?:\*\*)?[ \t]*(?:(?:[:：](?:\*\*)?[ \t]*)(.*)|\r?$)',row,re.I)
        if flow:
            if dest:fields[dest]=textwrap.dedent('\n'.join(buf)).strip()
            dest=flow[1].lower();buf=[flow[2]] if flow[2] is not None else []
            markers.append(dest.upper())
        elif dest:buf.append(row)
    if dest:fields[dest]=textwrap.dedent('\n'.join(buf)).strip()
    for k in ('proof','justify'):
        if fields[k].startswith(('by ','by\n')):fields[k]=fields[k][3:]
        fields[k]=textwrap.dedent(fields[k]).strip('\n')
    for k in ('proof','justify','fact'):
        if fields[k].upper()in ('NONE','N/A','-'):fields[k]=''
    fields['markers']=markers
    return fields
def raw(q,a,r,i):
    t=r-3 if r>=4 else r
    return read_json(B/'logs/calls'/q/a/f'{t}.{i}.json')
def event(q,a,r,i,k):return '_'.join((q,a,str(r),str(i),k))
def original(q):
    key=q['id'];name=q['src_name']
    if not hasattr(original,'form'):
        original.form=read_json(B/'data/FormalMATH_all.json')
        original.mini=(B/'data/Valid.lean').read_text()
    if key[0]=='M':
        v=re.findall(r'^theorem\s+'+re.escape(name)+r'(?=\s)(.*?)\s*:=\s*by\s+sorry\b',original.mini,re.M|re.S)
        assert len(v)==1
        source=v[0];s=source.replace('answer(','(')
    else:
        row=original.form[int(key[1:])];source=row['autoformalization']
        s=source.split('theorem '+name,1)[1].rsplit(':=',1)[0]
    assert digest(source)==q['raw_sha']and ''.join(s.split())==''.join((q['binders']+':'+q['goal']).split())
    stmt='theorem DtrGoal '+q['binders']+' : '+q['goal']+' := by'
    assert digest(stmt)==q['decl_sha']
    return stmt
def unpack(q,arm,run):
    """Reconstruct aliases from proof text. Resolve names only in this run or its own prefix."""
    qid=q['id'];original(q);existing={}
    if arm!='prefix':
        pre=read_json(B/'logs/runs'/qid/'prefix.json')
        for e in pre['events']:
            if (e['lemma']or {}).get('ok'):
                k='L'+str(e['round'])+str(e['seat']);existing[k]=(e,'prefix')
    for e in run['events']:
        z=raw(qid,arm,e['round'],e['seat']);fields=decode(z['content'])
        assert digest(z['content'])==e['reply_sha'] and fields['markers']==e['markers'] and fields['fact']==e['lemma_goal']
        assert bool(fields['proof'])==e['attempted']
        d='L'+str(e['round'])+str(e['seat'])
        for part in ('lemma','full'):
            result=e[part]
            if not result or not result['ok']:continue
            serial=event(qid,arm,e['round'],e['seat'],part)
            assert q['decl_sha']==result['decl_sha']==run['decl_sha']
            assert part=='lemma' or q['type_hash']==result['proofs'][-1]['type_hash']
            seen={};visiting=set()
            def build(entry,code,kind):
                ix='L'+str(entry['round'])+str(entry['seat'])
                symbol='DtrGoal' if kind=='full' else 'DtrLemma'+ix[1:]
                if symbol in seen:return
                assert symbol not in visiting
                visiting.add(symbol)
                x=decode(raw(qid,code,entry['round'],entry['seat'])['content'])
                body=x['proof']if kind=='full'else x['justify']
                goal=q['goal'] if kind=='full'else x['fact']
                assert not re.search(r'\b(sorry\w*|admit\w*|axiom)\b',body+' '+goal,re.I)
                cleaned=textwrap.dedent('\n'.join(row.partition('--')[0].rstrip()for row in body.replace('\t','  ').split('\n'))).strip('\n')
                assert not re.search(r'\b(?:run_tac|native_decide|set_option|import|unsafe|theorem|def|example|namespace|end|S2Run\w*|auditDirect|trustCompiler|eval|elab|Dtr\w*)\b|#eval',cleaned+' '+goal,re.I)
                def expand(m):
                    key=m[0]
                    assert key in existing and (key in entry['visible_in'] or (kind=='full'and key==ix))
                    ee,aa=existing[key]
                    assert aa==code or aa=='prefix'
                    assert ee['round']<entry['round'] or (kind=='full'and key==ix)
                    build(ee,aa,'lemma')
                    return '(@DtrLemma'+key[1:]+''.join(' '+d for d in q['args'])+')'
                expanded=re.sub(r'(?<![\w.])L[1-6][1-4](?!\w)',expand,cleaned)
                seen[symbol]=dict(name=symbol,goal=goal,binders=q['binders'],body=textwrap.indent(expanded,'  '))
                visiting.remove(symbol)
            build(e,arm,part)
            assert list(seen.values())==result['items'],serial
            if part=='lemma':existing[d]=(e,arm)
            yield serial,list(seen.values()),result
