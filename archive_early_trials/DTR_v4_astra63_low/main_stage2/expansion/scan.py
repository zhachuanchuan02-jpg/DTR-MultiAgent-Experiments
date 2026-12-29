"""Run from main_stage2 with python3 -B -m expansion.scan. No host imports."""
from common import *
from verifier import Worker,ENV,require_mathlib,lean_version,seal
from expansion.filters import *
from collections import Counter
import tarfile,subprocess,concurrent.futures as cf
X=BASE/'expansion'
FORMAL=ROOT.parent/'DTR_v2_lean_step5/data/FormalMATH_all.json'
PUTNAM=ROOT/'raw_sources/PutnamBench.tgz'
PIN={'formal':'4497c68a209c0591b58283257156876873ea800ab10649965c071c25100a22c9',
     'putnam':'39e72e0e489691f9ea60bc1f3c2dd8b51faad2c26ae4bc650da06c909ef78060'}
def lines(path):return [strict_load(x) for x in path.read_bytes().splitlines()]
def catalog():
    require(fhash(FORMAL)==PIN['formal'] and fhash(PUTNAM)==PIN['putnam'],'source digest')
    old=lines(ROOT/'audit/provenance_private.jsonl')
    excluded={v for r in old for v in (r['name'],r.get('alias'),r['decl_sha'],r.get('solution_sha'),r.get('refined_sha')) if v}
    data={}
    def add(k,raw,src,**ext):
        parsed=parse_decl(raw)
        if not parsed:return
        row=seal(dict(**parsed,raw_sha=sha(raw),source=src,**ext))
        if any(row.get(t) in excluded for t in ('name','alias','decl_sha','solution_sha','refined_sha')):return
        if any(len(''.join(n.split()))<6 for n in (row['name'],row.get('alias','------'))):return
        require(re.fullmatch(r'(?:open [\w .\n]+)?',row['opens']) is not None,'invalid scope')
        data[k]=row
    with tarfile.open(PUTNAM) as archive:
        for ent in archive:
            if ent.isfile() and '/lean4/src/' in ent.name and ent.name.endswith('.lean'):
                add('P'+Path(ent.name).stem[7:],archive.extractfile(ent).read().decode(),'PutnamBench',path=ent.name)
    for j,item in enumerate(read(FORMAL)):
        size=len(item['solution'] or '')
        if size<1500 or item['compiler_feedback_bool'] is not True or item['source'] not in ('olympid','omni','hardmath','blue_prove','u-math'):continue
        add('F'+str(j),item['autoformalization'],'FormalMATH',alias=item['theorem_names'],index=j,subset=item['source'],size=size,solution_sha=sha(item['solution']),refined_sha=sha(item['refined_statement']))
    return data
def codes(data):
    return {src+str(j).zfill(3):k for src in 'PF' for j,k in enumerate(sorted([q for q in data if q.startswith(src)],key=lambda q:(-data[q].get('size',0),q)),1)}
def groups(data):
    groups={}
    for line in (ROOT/'candidates.txt').read_text().splitlines():
        src,d,*nums=line.split()
        for i in nums:groups[src+i]=d
    return groups
class Static(Worker):
    def start(self):
        self.close()
        require_mathlib()
        require(fhash(X/'WorkerStatic.lean')=='760590e3ca6f0e8bae87eed180eb0e1e729e057ae8f2f0b2fbc59c2177c593ec','static worker drift')
        self.proc=subprocess.Popen([str(ENV/'runlean'),'--run',str(X/'WorkerStatic.lean')],cwd=ENV,
          stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True,bufsize=0,
          env={'HOME':str(ENV/'home'),'TMPDIR':str(ENV/'tmp'),'PATH':'/bin:/usr/bin','LANG':'en_US.UTF-8'})
        self.buf=b''
        try:require(self.recv(900)=='DTR_READY','scan startup')
        except BaseException:self.close();raise
    def static(self,q):
        job=dict(mode='static',extra=q['opens'],items=[dict(name='DtrGoal',binders=q['binders'],goal=q['goal'],body='')])
        self.proc.stdin.write((canonical(job)+'\n').encode())
        return strict_load(self.recv(300).removeprefix('DTR_RESULT '))
def scan(subset):
    s=Store();result=Counter()
    if not subset:return result
    with Static() as w:
        for token,r in subset:
            header=w.static(r);tactics={}
            if header['ok']:
                for t in TACTICS:
                    tactics[t]=w.verify(r,t)
                    if tactics[t]['ok']:break
            record=dict(header=header,checks=tactics,seal=sha(r))
            result[accepted(r,record)]+=1
            s.put('expansion/checks/'+token+'.json',record)
    require(w.proc is None,'worker left open')
    return result
def main():
    d=catalog();c=codes(d)
    if sys.argv[1]=='scan':
        lean=lean_version()
        Store().directory('expansion/checks')
        jobs=[(k,d[c[k]]) for k in dict.fromkeys(sys.argv[2:]) if not (X/'checks'/(k+'.json')).exists()]
        print('scanning',len(jobs),'two workers maximum',lean[:22],flush=True)
        with cf.ThreadPoolExecutor(2) as workers:
            print('done',sum(workers.map(scan,[jobs[::2],jobs[1::2]]),Counter()),flush=True)
    else:
        g=groups(d);print(Counter(k[0] for k in c),Counter(g[k] for k in d if k in g and k[0]=='P'))
        for k in sys.argv[2:]:
            r=d[c[k]];print(k,g.get(c[k],'-'),r.get('size',0),r['binders'][:55],r['goal'][:90])
if __name__=='__main__':main()
