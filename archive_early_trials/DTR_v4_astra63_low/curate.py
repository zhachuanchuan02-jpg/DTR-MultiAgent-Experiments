import csv, difflib, tarfile, io, collections, itertools, concurrent.futures
from verifier import *

RAW=ROOT/'raw_sources'
LOCAL=ROOT.parent/'DTR_v2_lean_step5/data'
OLD=ROOT.parent/'DTR_v3_golden'
TEMP=ROOT/'work'
DOM=('alg','num','dis','fun')
TACTICS='simp ring linarith nlinarith omega norm_num aesop decide positivity tauto'.split()
SOURCES={'P':'PutnamBench','T':'miniF2F Test','F':'FormalMATH','V':'miniF2F Valid'}

def flat(text):return ' '.join(text.split())
def parse_decl(raw):
    stripped=re.sub(r'/-.*?-/|--[^\n]*','',raw,flags=re.S)
    match=re.fullmatch(r'\s*(?:import Mathlib\s+)?((?:open [^\n]+\s+)*)theorem (\S+)\s*(.*?)\s*:=\s*(?:by\s*)?(?:sorry\s*)?',stripped,re.S)
    if not match:return
    opens,name,stmt=match.groups()
    stmt=flat(stmt)
    if re.search(r'\b(?:sorry|admit|theorem|axiom|def|abbrev|set_option|answer|unsafe|run_\w+|putnam\w*)\b|[#`"$]|\b(?:19|20)\d\d\b',stmt,re.I):return
    if len(stmt)>670 or ' by ' in stmt:return
    depth=0
    for pos,char in enumerate(stmt):
        if char==':' and not depth:break
        depth+=int(char in '({[')-int(char in ')}]')
    else:return
    binders,goal=stmt[:pos].strip(),stmt[pos+1:].strip()
    args=[];depth=0
    for pos,char in enumerate(binders):
        if not depth and char in '({[':
            group=binders[pos+1:].split(':',1)[0].split()
            if not group or any(not re.fullmatch(r"[\w'₀-₉]+",arg) or arg=='_' for arg in group):return
            args.extend(group)
        depth+=int(char in '({[')-int(char in ')}]')
    if depth or len(args)!=len(set(args)):return
    return dict(name=name,opens=opens.strip(),binders=binders,goal=goal,args=args)

def catalog():
    formal=read(LOCAL/'FormalMATH_all.json')
    valid=(LOCAL/'Valid.lean').read_text()
    old=list(csv.DictReader((OLD/'pool/manifest.csv').open(newline='')))
    meta=[json.loads(line) for line in (OLD/'audit/provenance.jsonl').read_text().splitlines()]
    hard=[json.loads(line) for line in (OLD/'hard_probe_astra63/audit/provenance_private.jsonl').read_text().splitlines()]
    require(len(old)==len(meta)==416 and len(hard)==24 and {item['id'] for item in old}=={item['id'] for item in meta},'old data')
    names={item['src_name'] for item in old+meta}|{item['name'] for item in hard}|{item.get('alias') for item in hard}
    mini={name:flat(body).replace('answer(', '(') for name,body in re.findall(r'^theorem (\S+)\s*(.*?)\s*:=\s*by\b',valid,re.M|re.S)}
    for item in hard:
        if 'index' in item:
            raw=formal[item['index']]['autoformalization'];body=flat(raw.split('theorem ')[1].split(None,1)[1].rsplit(':=',1)[0]).replace('(_ : 2 ≤ a)','(ha : 2 ≤ a)')
            require(sha(raw)==item['raw_sha'],'hard source drift')
        else:body=mini[item['name']]
        old.append(dict(id=item['id'],binders='',goal=body,decl_sha=sha('theorem DtrGoal '+body+' := by')))
    snapshots={};data={}
    def add(key,raw,**extra):
        parsed=parse_decl(raw)
        if parsed and parsed['name'] not in names and extra.get('alias','') not in names:
            data[key]=seal(dict(**parsed,raw_sha=sha(raw),source=SOURCES[key[0]],**extra))
    for repo in ['trishullab/PutnamBench','google-deepmind/miniF2F']:
        short=repo.split('/')[-1];commit=read(RAW/(short+'.head.json'))['sha'];archive=RAW/(short+'.tgz')
        snapshots[short]=dict(commit=commit,url=f'https://codeload.github.com/{repo}/tar.gz/{commit}',sha256=fhash(archive))
        with tarfile.open(archive) as bundle:
            for member in bundle:
                require(member.name.split('/')[0]==short+'-'+commit,'archive mismatch')
                if not member.isfile():continue
                if '/lean4/src/' in member.name and member.name.endswith('.lean'):
                    raw=bundle.extractfile(member).read().decode();add('P'+Path(member.name).stem[7:],raw,path=member.name)
                elif member.name.endswith('/MiniF2F/Test.lean'):
                    text=bundle.extractfile(member).read().decode()
                    for index,raw in enumerate(re.findall(r'^theorem .*?^\s*\bsorry\b',text,re.M|re.S)):
                        add('T'+str(index),raw,path=member.name)
    for path in [LOCAL/'FormalMATH_all.json',LOCAL/'Valid.lean']:
        snapshots[path.name]=dict(path=str(path),sha256=fhash(path))
    for index,item in enumerate(formal):
        size=len(item['solution'] or '')
        if size<1500 or item['compiler_feedback_bool'] is not True or item['source'] not in ('olympid','omni','hardmath','blue_prove','u-math'):continue
        add('F'+str(index),item['autoformalization'],alias=item['theorem_names'],index=index,subset=item['source'],size=size,solution_sha=sha(item['solution']),refined_sha=sha(item['refined_statement']))
    for index,(name,body) in enumerate(mini.items()):
        if '.variants.' not in name and 'answer(' not in valid.split('theorem '+name+' ',1)[-1].split(':= by',1)[0]:add('V'+str(index),'theorem '+name+' '+body+' := by sorry')
    return data,old,formal,snapshots

def shape(row):
    statement=flat(row['binders']+' : '+row['goal']).lstrip(' :')
    alpha=re.sub(r"(?<![.\w])[^\W\d_][₀-₉'0-9]*(?![.\w])",'@',statement)
    return [re.sub(r'\s+','',value) for value in (statement,alpha)]

def near(row,others):
    best=(0,'')
    for index,query in enumerate(shape(row)):
        matcher=difflib.SequenceMatcher(None,'',query,autojunk=False)
        for key,other in others.items():
            matcher.set_seq1(other[index])
            if matcher.real_quick_ratio()>best[0] and matcher.quick_ratio()>best[0]:best=max(best,(matcher.ratio(),key))
    return best

def screen(batch):
    with Worker() as worker:
        for key,row in batch:
            result=worker.static(row);checks={}
            if result['ok']:
                for tactic in TACTICS:
                    proof=worker.verify(row,tactic);checks[tactic]=proof
                    if proof['ok']:break
            put(TEMP/(key+'.json'),dict(header=result,checks=checks,seal=sha(row)))

def accepted(row,result):
    return (sha(row)==result['seal'] and result['header']['ok'] and set(result['checks'])==set(TACTICS) and
            all(not proof['ok'] and proof['error'] and not re.search(r'^(body:|safety:|statement:|bad input)|unknown tactic|unknown identifier|unapproved axioms|target type changed|untrusted placeholder',proof['error'],re.I) for proof in result['checks'].values()))

def groups():
    for line in (ROOT/'candidates.txt').read_text().splitlines():
        tag,domain,*indices=line.split()
        yield domain,[tag+index for index in indices]

if __name__=='__main__':
    data,old,formal,snapshots=catalog();put(RAW/'sources.json',snapshots)
    print(collections.Counter(key[0] for key in data))
    if sys.argv[1]=='scan':
        keys=sys.argv[2:] or [key for domain,group in groups() for key in group if key in data]
        todo=[(key,data[key]) for key in keys if not (TEMP/(key+'.json')).exists()]
        print(len(todo),flush=True)
        with concurrent.futures.ProcessPoolExecutor(4) as pool:list(pool.map(screen,[todo[offset::4] for offset in range(4)]))
    if sys.argv[1]=='list':
        for key,row in sorted(data.items(),key=lambda pair:-pair[1].get('size',0)):
            if key[0]!=sys.argv[2]:continue
            print(key,row.get('size',row['name'] if key[0]!='P' else ''),row['goal'][:95])
