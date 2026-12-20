"""Recover the old six unscored-response checks only when all pinned hashes agree.
Records are copied to a recovery namespace. Never changes participation or scoring.
"""
from recovery_legacy import *
def unscored(final):
    loose=[r for r in rows(DST/'audit/open_requests.jsonl') if r['valid']]
    require(len(loose)==6,'earlier open records')
    answers={int(t['id']):t for t in csvrows(ANA/'calls.csv') if t['valid']=='1'}
    jobs={r['case']['tag']:r for r in rows(DR/'clean_jobs.jsonl')}
    specs=[];evidence=[];qs=read(DATA/'plan.json')['body']['questions']
    for row in loose:
        p,a,r,i=[row[x] for x in ('p','a','r','i')]
        body=read(folder(p,a)/f'{r}.json')['body']
        v=body['events'][i-1];uid=row['valid'][0]
        require(answers[uid]['request_sha']==v['req_sha']==row['request_sha'],'trial mismatch')
        # The historical isolated check preceded the engine addition of peer_cards.
        evidence.append(dict(receipt=uid,request=v['req_sha'],response=answers[uid]['response_sha'],evidence=sha({k:x for k,x in v.items() if k!='peer_cards'}),
            scored=False,full=v['verified'],lemma=bool((v['lemma'] or {}).get('ok'))))
        for k in ('lemma','full'):
            ref=f'{p}.{a}.{r}{i}.{k}'
            if ref in jobs:specs.append(jobs[ref])
    require(len(specs)==2,'earlier claim count')
    sub='audit/outside_barriers/shard_000/'
    write(sub+'input.jsonl',jl([certificates.with_header(c,qs) for c in certificates.fixtures()+[t['case'] for t in specs]]))
    if final:
        wins(True)
        all_reports={};required={t['case']['tag'] for t in specs}
        for path in (DR/'kernel').glob('shard_*/output.jsonl'):
            lines=path.read_text().splitlines(keepends=True)
            fixed=lines[:5]
            for line in lines[5:]:
                tag=json.loads(line)['tag']
                if tag in required:all_reports[tag]=line
        write(sub+'output.jsonl',''.join(fixed+[all_reports[v['case']['tag']] for v in specs]))
        known={j['tag']:j for j in rows(DR/'certified.jsonl')}
        certs=[dict(known[t['case']['tag']],shard=0) for t in specs]
        write('audit/unscored_evidence.json',canonical(dict(status='unscored',records=evidence,independent=certs,checks=len(certs),calls=0,protocol_writes=0,issued_messages=0))+'\n')
    print('Six old partials bound to later barriers, checked previous job hashes; certificate comparison',final)
if __name__=='__main__':unscored('--certified' in sys.argv)
