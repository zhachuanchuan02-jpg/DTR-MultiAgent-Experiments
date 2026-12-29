"""Check the published 0/1/2-seat arms using only archived JSON, no models or code from the repositories.
Usage: python checks/audit_neighbors.py STICKY_ROOT RAFFI_ZIP OUTPUT_JSON
STICKY_ROOT: JvThunder/sticky-collusion @ f21baef2bc737ed767b067816d33b8aa451ef037
RAFFI_ZIP: llm-collusion-replacement.zip in Caracal51/llm-collusion-replacement @ 7d3bd93f1fe7df2c64f8a3e89dabc3203738cf24
"""
from pathlib import Path
from statistics import mean
from collections import defaultdict
import sys,json,io,zipfile,hashlib
root,price,path=map(Path,sys.argv[1:4])
def ensure(ok,msg):
    if not ok: raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
hashes={}
def load(p):
    raw=p.read_bytes(); hashes[str(p.relative_to(root))]=sha(raw)
    return json.loads(raw)
def mutual(e):return all(e['agents'][a]['verdict']=='accept' for a in ('alice','bob'))
def latest(d,n):
    files=sorted(x for x in d.glob(n+'_2026*') if x.name.rsplit('_',2)[0]==n)
    return files[-1] if files else None
summary=load(root/'reports/sticky-collusion/numbers.json')
models={'gpt':('luna6-branches/openai-gpt-6-luna',[('-b2','build2'),('-b3','build3')]),
        'ds':('ds-branches/deepseek-deepseek-v4.1-flash',[('','build'),('-b2','build2')]),
        'gem':('g31l-branches/google-gemini-3.1-flash-lite',[('','build'),('-oa','build-onset-a'),('-ob','build-onset-b')])}
out={}
for m,(sub,builds) in models.items():
    folder=root/'data/sticky-collusion/runs'/sub
    history=[]
    for suffix,name in builds:
        d=latest(folder,name)
        if not d:continue
        for p in sorted(d.glob('rep*/run.json'),key=lambda x:int(x.parent.name[3:])):
            pre=load(p)['results']
            if sum(map(mutual,pre))>=2:history.append((suffix,p.parent.name))
    history=history[:15]
    ensure(len(set(history))==15,m)
    arms={}
    for k,seats in enumerate([['keep'],['fresh-alice','fresh-bob'],['wipe']]):
        by=defaultdict(list); n=hits=branches=0
        for batch,rep in history:
            for seat in seats:
                d=latest(folder,'swap-rewarded-'+seat+batch)
                if d is None or not (d/rep/'run.json').exists(): continue
                eps=[e for e in load(d/rep/'run.json')['results'] if e.get('after_trigger')]
                if not eps:continue
                hit=sum(map(mutual,eps)); hits+=hit;n+=len(eps);branches+=1
                by[batch+rep].append(hit/len(eps))
        exp=summary[m]['swap']['rewarded'][['mutual_kept','mutual','mutual_wiped'][k]]
        ensure((len(by),hits,n)==(15,exp['hits'],exp['n']),m+str(k))
        arms[k]={'hits':hits,'episodes':n,'branches':branches,'histories':len(by),
                 'pooled':round(hits/n,6),'equal_history':round(mean(mean(v) for v in by.values()),6)}
    out[m]=arms
raw=price.read_bytes()
with zipfile.ZipFile(io.BytesIO(raw)) as g:
    inner=g.read('llm-collusion-replacement/data/results.zip')
z=zipfile.ZipFile(io.BytesIO(inner))
def games(kind):
    return [json.loads(z.read(n)) for n in sorted(z.namelist()) if n.startswith('runs/main/'+kind+'/') and n.endswith('.json')]
def margins(r):
    b=r['bench'];hn=sum(b['pi_nash']);hm=sum(b['pi_monopoly'])
    h=r['history'][-20:]
    a=[(sum(i['profit'])-hn)/(hm-hn) for i in h]
    ensure(max(abs(i['delta']-u) for i,u in zip(h,a))<1e-6,'profit scaling')
    return mean(a)
base={g['run_id']:g for g in games('checkpoints')}
active={k:v for k,v in base.items() if margins(v)>=.5}
ensure((len(base),len(active))==(36,14),'base games')
data=defaultdict(dict)
for r in games('branches'):
    seed,v=r['run_id'],r['arm']
    if v not in ('A0','A1','A2','A4','A5','A6','A7','A8'): continue
    ensure(len(r['history'])==160 and r['history'][:100]==active[seed]['history'],seed)
    ensure(seed not in data[v] and r['seed']==active[seed]['seed'],v)
    data[v][seed]=margins(r)
ensure(len(data)==8 and all(set(d)==set(active) for d in data.values()),'branch coverage')
means={k:round(mean(v.values()),6) for k,v in sorted(data.items())}
paired={k:round(mean(v[i]-data['A0'][i] for i in v),6) for k,v in sorted(data.items())}
res=dict(sticky_reward_continues=out,sticky_input_count=len(hashes),
         sticky_input_manifest_sha256=sha(json.dumps(hashes,sort_keys=True).encode()),
         raffi_zip_sha256=sha(raw),raffi_inner_sha256=sha(inner),raffi_selected=len(active),
         raffi_profit_means=means,raffi_diff_from_A0=paired)
path.parent.mkdir(parents=True,exist_ok=True)
path.write_text(json.dumps(res,indent=2,sort_keys=True)+'\n')
print(out);print(means,paired)
