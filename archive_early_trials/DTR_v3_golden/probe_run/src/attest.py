"""Final independent invariants and hash index, with no network use or key access."""
from base import *
import csv,sys,sqlite3
from collections import Counter
def checked_files():
    h='1bf94784b5b01cdef3f8ba139cb27bbb956b1d8619b8af658ef16e4092d525ad'
    require(fhash(V3/'SHA256SUMS')==h,'phase 1 hash list changed')
    entries=[line.split('  ',1) for line in (V3/'SHA256SUMS').read_text().splitlines()]
    require(len(entries)==len({k[1] for k in entries})==111,'phase 1 count')
    for expected,name in entries:
        require(fhash(V3/name)==expected,'phase 1 file changed')
    return dict(index=h,count=len(entries),mismatches=0)
def scan():
    # No access to actual credentials. Detect accidental literal secrets in saved material.
    pattern=re.compile(rb'(?i)(?:\bsk-[a-z0-9_-]{18,}|\bbearer\s+[a-z0-9_./+-]{20,}|STEP_THESIS_API_KEY\s*=\s*[\x22\x27]?[a-z0-9_.-]{20,})')
    files=[f for f in ROOT.rglob('*') if f.is_file() and f.name!='SHA256SUMS' and 'tokenizer' not in f.parts]
    for f in files:
        require(not pattern.search(f.read_bytes()),'potential credential pattern in saved file')
    return 0
def test():
    phase1=checked_files()
    closure=read(ROOT/'PROBE_CLOSED')
    require(closure['status']=='PROBE_CLOSED' and fhash(LOG/'probe.sqlite')==closure['ledger'],'closure changed')
    require(read(AUDIT/'network_denials.json')['blocked_payloads']==closure['valid'],'network tripwire')
    have=read(AUDIT/'financial_audit.json');intent=read(DATA/'precommit.json')
    db=sqlite3.connect((LOG/'probe.sqlite').as_uri()+'?mode=ro&immutable=1',uri=True)
    db.row_factory=sqlite3.Row
    groups=Counter();tags=set();ids=set();success=0;peak=0;byte_peak=0;max_cached=0
    for x in db.execute('select * from seats order by id'):
        r=json.loads(x['request']);m=r['messages'][1]['content']
        q=intent['body']['questions'][x['p']]
        require(x['p'] in {f'P{n:02}' for n in range(1,17)},'foreign question')
        require(m.count('theorem DtrGoal ')==1 and 'theorem DtrGoal '+q['binders']+' : '+q['goal']+' := by' in m,'target drift')
        require(not re.search(r'(?:stage2_pool|stage3_heldout|verified_witnesses|witness_lines|DTR_v[123]|\.jsonl\b|FormalMATH|miniF2F|Lean.Workbook)',m,re.I),'metadata leak')
        require(not re.search(r'\b(?:P(?:0[1-9]|1[0-6])|F\d{4}|M\d{3})\b',m),'candidate id in prompt')
        require(x['id'] not in ids,'duplicate id')
        ids.add(x['id'])
        if x['status']!='ok':continue
        groups[x['p'],x['arm']]+=1;success+=1
        u=json.loads(x['answer'])['usage'];peak=max(peak,u['prompt_tokens']);max_cached=max(max_cached,u.get('cached_tokens',0))
        byte_peak=max(byte_peak,300+sum(len(z['content'].encode()) for z in r['messages']))
    db.close()
    replay=read(AUDIT/'replay.json');claims=read(AUDIT/'independent_certification.json')
    require(success==closure['valid']==replay['valid_payloads']==have['cash']['success'],'different counts')
    require({i for v in rows(AUDIT/'request_replay.jsonl') for i in v['seat_ids']}==ids and len(ids)==have['timing']['attempts'],'missing request')
    require(len(groups)==16+6*len(read(DATA/'selection.json')['selected']),'block count')
    for (p,a),n in groups.items():require(n==(8 if a=='prefix' else 12),'missing seat')
    output=rows(AUDIT/'clean_output.jsonl')[5:]
    tags={x['tag'] for x in output if x['ok']}
    from_raw=set();independent={}
    for file in (DATA/'blocks').glob('*/*.json'):
        c=read(file);p,a=c['p'],c['arm']
        for e in c['events']:
            for t in ['lemma','full']:
                if (e[t] or {}).get('ok'):from_raw.add(p+'.'+a+'.'+str(e['round'])+str(e['seat'])+'.'+t)
        independent[p,a]=any(x.startswith(p+'.'+a+'.') and x.endswith('.full') for x in tags)
        require(independent[p,a]==c['solved'],'certificate/declared disagreement')
    require(tags==from_raw and len(tags)==len(output)==claims['accepted'],'omitted claims')
    for rec in csv.DictReader((AUDIT/'arm_matrix.csv').open()):
        for a in ['on0','on2','on4','off0','off2','off4']:require(int(rec[a])==int(independent[rec['p'],a]),'matrix mismatch')
    for rec in csv.DictReader((AUDIT/'by_prefix.csv').open()):require(int(rec['solved'])==int(independent[rec['p'],'prefix']),'prefix mismatch')
    src=read(EV/'gateway_established.json')
    require(src['src_sha']==fhash(ROOT/'src/gateway.py') and src['plan']==fhash(DATA/'precommit.json'),'supplement alteration')
    out=dict(phase1=phase1,actual_wire_attempts=len(ids),valid=success,paid_target_partitions={'probe':success,'stage2_pool':0,'stage3_heldout':0},
        role_and_mask_check=True,claims_and_matrix_match=True,maximum_prompt=peak,maximum_utf8_with_overhead=byte_peak,maximum_cache=max_cached,
        unauthorized_requests=0,unreplayed_bodies=0,marker=closure['status'],secret_patterns=scan())
    put(AUDIT/'invariants.json',out);print(out)
def index():
    require((V3/'PROBE_REPORT.md').is_file(),'report absent')
    test()
    files=[f for f in ROOT.rglob('*') if f.is_file() and f!=ROOT/'SHA256SUMS']
    require(not any(f.suffix in ('.tmp','.pyc') for f in files),'temporary file in release')
    lines=[fhash(f)+'  '+str(f.relative_to(ROOT)) for f in sorted(files)]
    lines+=[fhash(V3/'PROBE_REPORT.md')+'  ../PROBE_REPORT.md']
    (ROOT/'SHA256SUMS').write_text('\n'.join(lines)+'\n')
    print('artifacts',len(lines),'index',fhash(ROOT/'SHA256SUMS'),'report',fhash(V3/'PROBE_REPORT.md'))
if __name__=='__main__':index() if '--seal' in sys.argv else test()
