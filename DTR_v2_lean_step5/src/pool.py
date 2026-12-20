"""Public immutable statements only. No reference proof or informal solution in the task export."""
import sys, re, json, collections, random, time
from common import *
from verifier import Worker,seal
D=ROOT/'data'
MINI='57fd247dd3539ce91e6c9659d00490c5b473b4d1aafae53f46455c92419b8850'
FORM='4497c68a209c0591b58283257156876873ea800ab10649965c071c25100a22c9'
TRIVIAL=['simp','omega','linarith','ring','norm_num','nlinarith','positivity','rfl']
def split(statement):
    s=re.sub(r'\s+',' ',statement).strip()
    b=[];args=[]
    while s and s[0] in '({':
        dep=0
        for i,c in enumerate(s):
            if c in '({[':dep+=1
            if c in ')}]':dep-=1
            if dep==0:break
        if dep or ':' not in s[:i]:return
        vs=s[1:i].split(':',1)[0].strip().split()
        if not vs or any(not re.fullmatch(r"[a-zA-ZΑ-Ωα-ω][\w₀-₉']*",v) for v in vs):return
        args+=vs;b.append(s[:i+1]);s=s[i+1:].strip()
    if not s.startswith(':') or not s[1:].strip() or len(args)!=len(set(args)):return
    return dict(binders=' '.join(b),goal=s[1:].strip(),args=args)
def question(id,name,source,raw,s):
    if re.search(r'--|/-|\b(?:by|def|sorry|admit|axiom|theorem|example|set_option|where|let|run_tac|theorem|elab|unsafe|open|native_decide|answer)\b|[;"\x60#]|:=|\?_',s):return
    a=split(s)
    if not a or len(a['goal'])>265 or len(a['binders'])>360:return
    return seal(dict(id=id,src_name=name,source=source,raw_sha=sha(raw),**a))
def frame():
    require(fhash(D/'Valid.lean')==MINI and fhash(D/'FormalMATH_all.json')==FORM,'unexpected source hash')
    raw=(D/'Valid.lean').read_text()
    mini=[(k,s) for k,s in re.findall(r'(?ms)^theorem\s+(\S+)(.*?)\s*:=\s*by\s+sorry\b',raw) if '.variants.' not in k]
    require(len(mini)==244,'variant exclusion')
    for i,(k,s) in enumerate(mini,1):
        q=question(f'M{i:03d}',k,'miniF2F',s,s.replace('answer(','('))
        if q:yield q
    for i,item in enumerate(read(D/'FormalMATH_all.json')):
        raw=item['autoformalization']
        if not item['compiler_feedback_bool'] or not isinstance(raw,str):continue
        m=re.fullmatch(r'\s*import Mathlib\s+(?:(?:open (?:scoped )?(?:Real|Nat|BigOperators|Topology|Polynomial)(?: (?:Real|Nat|BigOperators|Topology|Polynomial))*)\s+)*theorem\s+(\w+)\s*(.*?)\s*:=\s*by\s*',raw,re.S)
        if not m:continue
        q=question(f'F{i:04d}',m[1],item['source'],raw,m[2])
        if q and 37<=len(m[2])<=260 and len(q['args'])<=13 and q['args'] and re.search('[ℝℕℤℚ]',q['binders']):
            if re.search(r'Euclidean|Collinear|Continuous|Differentiable|IsGreatest|IsLeast|Set\.I|∫|Tendsto|Filter\.|sInf|sSup|∀.*∀.*∀|Complex\.|[0-9]{6,}',m[2]):continue
            yield q
def normal(q,digits=False):
    s=q['binders']+' : '+q['goal']
    for i,a in enumerate(q['args']):s=re.sub(r'(?<![\w.])'+re.escape(a)+r"(?![\w'])",'V'+chr(65+i),s)
    if digits:s=re.sub(r'\d+','N',s)
    return re.sub(r'[(){}\s]','',s)
def show(q):
    return q['id']+' '+q['binders']+' : '+q['goal']
def screen(qs,output):
    done={a['id'] for a in rows(output)} if output.exists() else set()
    qs=[q for q in qs if q['id'] not in done]
    if not qs:return
    with Worker() as w:
        for j,q in enumerate(qs):
            record=dict(id=q['id'],decl_sha=q['decl_sha'],tests={})
            r=w.static(q)
            record.update(static=r['ok'],type_hash=r.get('type_hash'))
            if r['ok']:
                for tactic in TRIVIAL:
                    res=w.verify(q,tactic)
                    tag='solved' if res['ok'] else 'timeout' if re.search('heartbeat|timed out|resource limit|maximum recursion',res.get('error',''),re.I) else 'fail'
                    record['tests'][tactic]=dict(status=tag,seconds=res['seconds'],error_sha=sha(res.get('error','')))
                    if tag!='fail':break
            else:record.update(error=r.get('error','')[:220])
            record['eligible']=len(record['tests'])==len(TRIVIAL) and all(a['status']=='fail' for a in record['tests'].values())
            append(output,record)
            if (j+1)%10==0:print(j+1,'of',len(qs),q['id'],utctime(),flush=True)
def summary():
    data=rows(D/'screen.jsonl')+rows(D/'formal_screen.jsonl')
    return collections.Counter('admit' if r['eligible'] else 'bad_goal' if not r['static'] else next((t+'_'+v['status'] for t,v in r['tests'].items() if v['status']!='fail'),'other') for r in data)
if __name__=='__main__':
    qs=list(frame())
    if sys.argv[1]=='list':
        for head in ['M','F']:
            a=[q for q in qs if q['id'][0]==head]
            print(head,len(a),collections.Counter(x['source'] for x in a))
            (D/(head+'.txt')).write_text(''.join(show(x)+'\n' for x in a))
    elif sys.argv[1]=='screen':
        selected=set((D/'shortlist.txt').read_text().split())
        ss=[q for q in qs if q['id'] in selected]
        require(len(selected)==len(ss),'missing shortlist item')
        screen([q for q in ss if q['id'][0]=='M'],D/'screen.jsonl')
        screen([q for q in ss if q['id'][0]=='F'],D/'formal_screen.jsonl')
        print(summary())
