"""Rebuild the blinded expansion from two pinned sources and local Lean evidence."""
from expansion.scan import *
import csv,io
from plan import EXP_COUNTS
from verifier import declaration
EXCLUSIONS=X/'v3_exclusions.jsonl'
def names(r):
    words=r.get('names',[])+[r.get(k) for k in ('name','alias','src_name')]
    return {''.join(w.casefold().split()) for w in words if w}
def v3_rows():
    require(EXCLUSIONS.is_file() and EXCLUSIONS.resolve()==EXCLUSIONS and not EXCLUSIONS.is_symlink()
            and EXCLUSIONS.stat().st_nlink==1,'missing independent v3 exclusion index')
    rows=lines(EXCLUSIONS)
    require(len(rows)==len({r['id'] for r in rows})==440,'v3 exclusion count')
    for r in rows:
        require(names(r) and re.fullmatch('[0-9a-f]{64}',r['decl_sha']) and str(r['type_hash']).isdigit(),'v3 exclusion fields')
        if 'shape' not in r:r['shape']=shape(r)
        require(len(r['shape'])==2 and all(isinstance(t,str) and t for t in r['shape']),'v3 shape')
    return rows
def compare_to(rows,reference):
    forbidden=set().union(*(names(r) for r in reference))
    decls={r['decl_sha'] for r in reference}
    types={str(r['type_hash']) for r in reference}
    hashes={r.get(k) for r in reference for k in ('raw_sha','solution_sha','refined_sha') if r.get(k)}
    ref={r['id']:r['shape'] if 'shape' in r else shape(r) for r in reference}
    tests={}
    for r in rows:
        k=r['id']
        require(not names(r).intersection(forbidden) and r['decl_sha'] not in decls and str(r['type_hash']) not in types
                and not hashes.intersection({r.get(f) for f in ('raw_sha','solution_sha','refined_sha')}),'exact collision '+k)
        score,_=near(r,ref)
        require(score<.85,'near collision '+k+' '+str(score))
        tests[k]=score
        if not reference:
            forbidden.update(names(r));decls.add(r['decl_sha']);types.add(str(r['type_hash']))
            hashes.update(r[f] for f in ('raw_sha','solution_sha','refined_sha') if r.get(f))
            ref[k]=shape(r)
    return tests
def compare_v3(rows):
    ref=v3_rows()
    scores=compare_to(rows,ref)
    return dict(count=440,reference_sha=fhash(EXCLUSIONS),max_similarity=max(scores.values()),scores=scores,
                name_hits=0,decl_hits=0,type_hits=0)
def build(write=False):
    data=catalog();codeset=codes(data);selection=read(X/'selection.json')
    require({d:len(v) for d,v in selection.items()}==EXP_COUNTS,'bad selection')
    require(sum(t.startswith('P') for t in selection['alg'])>=22,'algebra cross')
    previous=lines(ROOT/'audit/provenance_private.jsonl')
    types={r['id']:r['type_hash'] for p in ('probe_20','main_pool_120') for r in lines(ROOT/('pool/'+p+'.jsonl'))}
    require(len(previous)==len(types)==140,'main+probe count')
    for r in previous:r['type_hash']=types[r['id']]
    candidates=[(d,t) for d in DOM for t in selection[d]]
    candidates.sort(key=lambda dt: (H('expansion-row',data[codeset[dt[1]]]['decl_sha']),dt[1]))
    public=[];private=[];checks={}
    for i,(domain,t) in enumerate(candidates,1):
        ident=f'V4X{i:03}'
        r=data[codeset[t]];record=read(X/'checks'/(t+'.json'))
        require(accepted(r,record) and not any('lean timeout' in v['error'].lower() for v in record['checks'].values()),'invalid scan '+t)
        checks[ident]=record
        public.append(dict(id=ident,domain=domain,type_hash=record['header']['type_hash'],
            **{k:r[k] for k in ('opens','binders','goal','args','decl_sha')}))
        private.append(dict(r,**public[-1],token=t,check_sha=sha(record)))
    old=compare_to(private,previous);internal=compare_to(private,[])
    for r in private:
        r['nearest_v4']=old[r['id']];r['nearest_internal']=internal[r['id']]
    report=dict(count=80,static=80,tactic_failures=800,version=read(ROOT/'audit/stage0.json')['version'],
         sources=PIN,previous=140,max_previous=max(old.values()),max_internal=max(internal.values()),
         distribution={d:dict(Counter(r['source'] for r in private if r['domain']==d)) for d in DOM},
         formal_solution_chars=sorted(r['size'] for r in private if r['source']=='FormalMATH'))
    buf=io.StringIO();w=csv.DictWriter(buf,fieldnames=['id','domain','decl_sha','type_hash'],extrasaction='ignore',lineterminator='\n')
    w.writeheader();w.writerows(public)
    pack=lambda rows:''.join(canonical(r)+'\n' for r in rows)
    files={'expansion_pool.jsonl':pack(public),'manifest.csv':buf.getvalue(),'provenance_private.jsonl':pack(private),
           'screening.json':canonical(sealed(report))+'\n','baseline_records.json':canonical(sealed(checks))+'\n'}
    files['SHA256SUMS']=''.join(f'{sha(v)}  {k}\n' for k,v in sorted(files.items()))
    s=Store()
    for k,v in files.items():
        if write:s.write('expansion/'+k,v)
        else:require(s.raw('expansion/'+k)==v.encode(),'reproduction drift '+k)
    return report,private
if __name__=='__main__':
    report,private=build('--build' in sys.argv)
    print({k:v for k,v in report.items() if k not in ('formal_solution_chars','sources','version')})
    if EXCLUSIONS.exists():print('v3 max',compare_v3(private)['max_similarity'])
    else:print('PENDING v3 exclusion evidence')
