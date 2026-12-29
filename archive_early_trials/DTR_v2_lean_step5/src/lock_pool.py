from pool import *
import csv
# Selected before any paid calls. Root name not sent to the solver.
CAL='M007 F0186 M064 F3647 M037 F1746 M076 F3103 M216 F3746 M002 F4601 M228 F2423'.split()
# Extra exclusions: avoid near-framing duplicates, easily evaluated anchors,
# and formalizations whose truth or non-vacuity warrants more review.
SKIP=set('M010 M038 M063 M124 M164 M201 F4194 F4407 F4325 F0686 F2468 F2764 F0977 F2115 F2522 F4719 F5365 F4819 F0666 M167 F3244'.split())
def lock():
    review={a['id']:a for a in csv.DictReader((D/'review.tsv').open(),delimiter='\t')}
    tests={r['id']:r for p in (D/'screen.jsonl',D/'formal_screen.jsonl') for r in rows(p)}
    require(len(tests)==369 and set(tests)==set((D/'shortlist.txt').read_text().split()),'incomplete screen')
    valid={};norms=[set(),set()]
    for q in frame():
        i=q['id']
        if i not in review or not tests[i]['eligible'] or i in SKIP:continue
        a=tests[i]
        require(a['static'] and set(a['tests'])==set(TRIVIAL) and q['decl_sha']==a['decl_sha'] and all(x['status']=='fail' for x in a['tests'].values()),'invalid screening')
        for flag in (False,True):
            h=sha(normal(q,flag));require(h not in norms[flag],'normalized duplicate '+i);norms[flag].add(h)
        valid[i]=dict(**q,type_hash=a['type_hash'],stratum=review[i]['stratum'],family=review[i]['family'],alpha_sha=sha(normal(q)),skeleton_sha=sha(normal(q,True)),split='calibration' if i in CAL else 'held_out')
    require(all(len({q[k] for q in valid.values()})==len(valid) for k in ('decl_sha','type_hash','family','id','raw_sha')),'duplicate')
    train=[valid[i] for i in CAL]
    rest=sorted([q for i,q in valid.items() if i not in CAL],key=lambda q:sha(['DTR-SEPARATE-HOLDOUT-v1',q['decl_sha']]))
    print('locked',len(train),len(rest),collections.Counter((x['id'][0],x['stratum']) for x in train),collections.Counter((x['id'][0],x['stratum']) for x in rest))
    require(len(rest)==86,'unexpected size')
    put(D/'calibration.json',train,locked=True);put(D/'held_out.json',rest,locked=True)
    with (D/'pool_manifest.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(train[0]));w.writeheader();w.writerows(train+rest)
    plan=dict(calibration={q['id']:q['decl_sha'] for q in train},order=CAL,options=dict(effort='low',max_tokens=2048,seed=True,temperature=0.2),
              pilot_sha=fhash(D/'calibration.json'),reserve_sha=fhash(D/'held_out.json'),pool_sha=fhash(D/'pool_manifest.csv'),
              inputs_sha={p:fhash(D/p) for p in ('review.tsv','screen.jsonl','formal_screen.jsonl','Valid.lean','FormalMATH_all.json')},
              inspection_rule='priority by prefix: one highest count of verified facts, one most repeated primary errors, one by hash among the remaining unsolved. Break ties by SHA256. Stop before a new full block if budget margin is insufficient.',
              ceiling_CNY=35,arms=['on0','on2','on4','off0','off2','off4','placebo'],locked_stage='Gate 1')
    put(D/'gate1_plan.json',plan,locked=True)
    h=D/'gate1_plan.sha256'
    if not h.exists():h.write_text(sha(plan)+'\n');h.chmod(0o400)
    require(h.read_text().strip()==sha(plan),'plan mismatch')
if __name__=='__main__':lock()
