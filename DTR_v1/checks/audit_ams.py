"""Read-only re-tabulation. Python 3.9+; pass a local checkout at PIN and an empty output path.
No imports from the checkout, network, pickle, agent-generated code, or model calls.
Optional --reference-dir: 09.parquet and 10.parquet from the two pinned MathArena datasets (requires duckdb).
The hand-audited semantic notes in the report are independent of these equality checks.
"""
import argparse, collections, csv, hashlib, json, re, subprocess
from pathlib import Path

PIN = "01d0d184fbe47448c908afdca060dee4e1374b6a"
REF = {"09":"3f9f6f1575f5da9dbe0f2a8124a033b0b6587e64d3a789a4ad30309fdd925b49",
       "10":"828559c01516a6da3630c3b67eb3cf4e3791cfdad5693c776104c8ce44c847a8"}
def check(x,why):
    if not x: raise ValueError(why)
def one(s): return " ".join(s.split())
def sha(s): return hashlib.sha256(s).hexdigest()
def bools(s):
    check(s in ('True','False'),s)
    return s=='True'
def main():
    q=argparse.ArgumentParser()
    q.add_argument("repo",type=Path)
    q.add_argument("out",type=Path)
    q.add_argument("--reference-dir",type=Path)
    args=q.parse_args()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    base=args.repo/'prover'
    def git(*cmd): return subprocess.check_output(['git','-C',str(args.repo),*cmd],text=True).strip()
    check(git("rev-parse","HEAD")==PIN,"wrong AMS revision")
    check(not git('status','--porcelain','--','prover'),"prover working tree changed")
    inputs={}
    def read(p):
        f=(base/p);raw=f.read_bytes()
        inputs[str(p)]=sha(raw)
        return raw.decode('utf8')
    def j(p):return json.loads(read(p))
    def jl(p):return [json.loads(line) for line in read(p).splitlines() if line.strip()] if (base/p).exists() else []
    def rows(p):return list(csv.DictReader(read('results/'+p+'.csv').splitlines()))
    spec=j('results/runs.json')
    grades=j('results/archive_grades.json')
    cases=rows('full_system')
    tc={r['folder']:r for r in rows('full_system_teams')}
    ref={}
    if args.reference_dir:
        import duckdb
        for mon,expected in REF.items():
            p=args.reference_dir/(mon+'.parquet'); check(sha(p.read_bytes())==expected,mon)
            for i,s in duckdb.read_parquet(str(p)).project('problem_idx,answer').fetchall():
                ref[(mon,'p'+str(i))]=s
    compare=[]; results=[]; all_teams=[]; versions=collections.Counter(); visited=set()
    for case in cases:
        m,p=case['month'],case['problem'];mon='09' if m=='september' else '10'
        pid=str(int(p[1:])+(1000 if mon=='10' else 0))
        archives=spec[m]['full'][pid]
        group=[]; spent=0; settings=[]
        for a in archives:
            folder=Path('runs/archive')/a
            state=j(folder/'state.json'); cfg=j(folder/'settings.json')
            check(cfg['problem']==int(pid) and cfg['agents']==4 and cfg['model']=='gpt-6.1-sol',a)
            settings.append((cfg['budget'],cfg['exp_budget']))
            spent+=state['spent']
            rule=cfg.get('stop_rule','manager')
            versions[(rule,cfg.get('gate','-'),cfg['step_turns'])]+=1
            later={r["id"].split('/')[-1]:r for r in jl(Path('runs/stopbench/results/verify')/('archive__'+a+'.jsonl'))}
            nodes={n['id']:n for n in state['nodes']}
            if a==archives[0]:explorers=len(nodes)
            for e in state['experiments']:
                dest=folder/e['id']
                if not (base/dest).is_dir():continue
                loc=str(dest); g=grades[a+'/'+e['id']]
                t=tc[loc];visited.add(loc)
                check(t['month']==m and t['problem']==p and t['right']==str(g['correct']) and t['graded_by']==g['by'],loc)
                check(one(e['answer'])==t['told'],loc+' answer')
                nd=nodes[e['node']]
                raw=(nd.get('belief') or {}).get('answer') or ''
                judged=(nd.get('judge') or {}).get('answer') or ''
                if g['correct']:
                    node_record=j(folder/'nodes'/e['node']/'node.json')
                    check(node_record.get('belief')==nd.get('belief') and node_record.get('judge')==nd.get('judge'),loc+' proposer record')
                    check(raw and one(judged)==t['told'],loc+' missing proposing node or judge mismatch')
                team=j(dest/'settings.json')
                check(team['n']==4,loc+' size')
                live=(e.get('manager') or {}).get('new') is True
                v=e.get('verify') or {}
                if rule=='manager':
                    v=later.get(e['id']) or {}
                    if not v and (base/dest/'verify/result.json').is_file():v=j(dest/'verify/result.json')
                check(live==bools(t['accepted']),loc+' stop')
                if rule=='verify':
                    check(t['verdict']==(v.get('verdict') or ''),loc+' verdict')
                    if live:check(v.get('stop') is True,loc+' verifier')
                else:check(t['stop_afterwards']==str(v.get('stop','')),loc+' later')
                r=dict(path=loc,month=mon,problem=p,record_order=len(group)+1,team=e['id'],node=e['node'],
                       origin_belief_sha256=sha(raw.encode()),assigned_sha256=sha(t['told'].encode()),
                       match=int(g['correct']),label=g['by'],rule=rule,live=int(live),
                       verifier_stop=int(v.get('stop') is True),verdict=v.get('verdict'),
                       gap_ack=v.get('acknowledged'),self_report=t['report'],team_usd=t['cost'])
                all_teams.append(r);group.append(r)
        check(round(spent,4)==float(case['cost']) and len(group)==int(case['teams']),pid+' costs or teams')
        check(explorers==int(case['explorers']),pid+' explorers')
        positive=[x for x in group if x['match']]
        check(len(positive)==1,pid+' number labelled right changed')
        pos=positive[0];rank=pos['record_order']
        check(rank==int(case['right_answer_told']),pid+' assignment order')
        official=next((r for r in group if r['live']),None) or next((r for r in group if r['verifier_stop']),None)
        solved=bool(official and official['match'] and official['verifier_stop'])
        check(solved==bools(case['solved']),pid+' reconciled success')
        if ref:
            ans=ref[(mon,p)]; told=tc[pos['path']]['told']
            if pid=='1041':
                def ranges(s):return re.findall(r'\[([0-9,N-]+)\]_2',s.replace("2^m","N").replace(" ",""))
                check(len(ranges(ans))==33 and ranges(ans)==ranges(told),"33 range pairs")
            compare.append(dict(month=mon,problem=p,reference_sha256=sha(ans.encode()),assigned_sha256=pos['assigned_sha256']))
        results.append(dict(month=mon,problem=p,archives=len(archives),nodes=explorers,teams=len(group),
            match_order=rank,team=pos['team'],node=pos['node'],grade=pos['label'],reported=pos['self_report'],
            verdict=pos['verdict'],gap_ack=pos['gap_ack'],live_match=pos['live'],solved=int(solved),
            rule=pos['rule'],usd=round(spent,4),budget_usd=settings[-1][0],team_budget_usd=settings[-1][1],
            source='https://github.com/agent-sciences/agent-management-science-results/blob/'+PIN+'/prover/'+pos['path'].rsplit('/',1)[0]+'/state.json'))
    check(visited==set(tc) and len(visited)==len(all_teams),'team roster')
    extra={'runs/archive/'+k for k in grades}-visited
    check(len(extra)+len(visited)==len(grades),'grade keys')
    outside=[dict(path=z,assigned_match=int(grades[z.removeprefix('runs/archive/')]['correct'])) for z in sorted(extra)]
    runs=rows('runs'); b=collections.defaultdict(list);oct1=[]
    for r in runs:
        f=Path(r['folder']);cfg=j(f/'settings.json');summ=j(f/'summary.json')
        check((cfg['problem']%100)==int(r['problem'][1:]) and cfg['n']==int(r['agents']) and abs(summ['cost']-float(r['cost']))<0.000051,str(f)+' cost')
        if r['system']=='told':
            vr=jl(Path('runs/stopbench/results/verify')/('swarm__'+f.name+'.jsonl'))[0]
            check(vr['stop']==bools(r['solved']),str(f)); continue
        raw=j(f/'reading.json')
        check(raw['solved']==(raw['stop'] and raw['correct'] is True)==bools(r['solved']),str(f))
        if r['month']=='october' and r['system']=='lone' and r['run_no']=='1':oct1.append(r)
        if int(r['problem'][1:]) in {x % 100 for x in spec[r['month']]['problems']}:
            b[(r['month'],r['problem'],r['system'])].append(r)
    check(len(oct1)==47 and len({x['problem'] for x in oct1})==47,'October screen')
    missed={r['problem'] for r in oct1 if not bools(r['solved'])}
    check(missed|{'p38'}=={'p'+str(i % 100) for i in spec['october']['problems']},'screen')
    transitions=collections.Counter()
    for r in results:
        m='september' if r['month']=='09' else 'october'
        solo=sorted(b[m,r['problem'],'lone'],key=lambda v:int(v['run_no']))
        team=b[m,r['problem'],'team']; check(len(team)==1 and len(solo)>0,'baselines')
        r.update(lone_n=len(solo),lone_first=int(bools(solo[0]['solved'])),lone_any=int(any(bools(x['solved']) for x in solo)),
                 one_team=int(bools(team[0]['solved'])))
        transitions[str(r['one_team'])+'->'+str(r['solved'])]+=1
    costs={}
    for label in ('lone','team'):
        sample=[x for (m,p,s),v in b.items() if label==s for x in v]
        costs[label]=dict(runs=len(sample),model_usd=round(sum(float(x['cost']) for x in sample),4),
            reading_usd=round(sum(float(x['reading_cost']) for x in sample if x['reading_cost']),4),
            wrong_stops=sum(bools(x['stop']) and not bools(x['solved']) for x in sample))
    stats=dict(ams_commit=PIN,grade_keys=len(grades),outside_team_roster=len(extra),outside_positive=sum(x['assigned_match'] for x in outside),source_files_read=len(inputs),baseline_runs=len(runs),october_first_pass=47-len(missed),
               raw_settings={str(k):v for k,v in versions.items()},questions=len(cases),teams=len(all_teams),
               positive_labels=dict(collections.Counter(r['grade'] for r in results)),
               order_histogram=dict(collections.Counter(r['match_order'] for r in results)),
               sums={k:round(sum(x[k] for x in results),4) for k in ('archives','nodes','usd','live_match','solved','lone_first','lone_any','one_team')},
               one_team_to_full=dict(transitions),costs=costs,reference_hashes=REF if ref else None)
    def write_csv(name,records):
        with (out/name).open('w',encoding='utf8',newline='') as fh:
            w=csv.DictWriter(fh,fieldnames=list(records[0]));w.writeheader();w.writerows(records)
    write_csv("ams_23.csv",results);write_csv("ams_86.csv",all_teams)
    if outside:write_csv("ams_outside_roster.csv",outside)
    if ref:write_csv("ams_reference_hashes.csv",compare)
    (out/'ams_summary.json').write_text(json.dumps(stats,indent=2,sort_keys=True)+'\n')
    (out/'ams_inputs.sha256').write_text(''.join(f'{v}  prover/{k}\n' for k,v in sorted(inputs.items())))
    print(json.dumps(stats,ensure_ascii=False))
if __name__=='__main__':main()
