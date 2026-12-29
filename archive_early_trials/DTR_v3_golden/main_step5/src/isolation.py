from common import *
def check_old():
    out={}
    for root in (V3,V3/'probe_run'):
        before=read(EV/('before_'+root.name+'.json'))
        for name,b in before.items():
            x=(root/name).stat()
            require([x.st_dev,x.st_ino,x.st_mode,x.st_size,x.st_mtime_ns,x.st_ctime_ns]==b,'sealed file metadata changed')
        out[root.name]=len(before)-1
    return out
def run():
    old=check_old();m=selection();ev=read(AUDIT/'replay.json')
    n=len(m['selected'])+len(m['repeated'])
    require(ev['off_checked']==60*n and ev['on_new_cards']==120*n and ev['valid_payloads']==2560+120*n,'replay counts')
    roots=read(DATA/'plan.json')['body']['questions'];names=set(roots)
    db=dbopen();total=0;starts={};visits=Counter()
    require(len(names)==320,'wrong approved input')
    from replay import parse,trim,decl
    amendment=read(EV/'echo_amendment.json')
    require(fhash(EV/'echo_amendment.json')==(EV/'echo_amendment.sha256').read_text().split()[0],'amendment drift')
    for name,h in amendment['files'].items():require(fhash(ROOT/name)==h,'supplemental guard drift')
    extra=EV/'io_read_limit.json'
    require(fhash(extra)==(EV/'io_read_limit.sha256').read_text().split()[0],'I/O amendment')
    for name,h in read(extra)['files'].items():require(fhash(ROOT/name)==h,'support files')
    revision=EV/'matcher_boundary.json'
    require(fhash(revision)==(EV/'matcher_boundary.sha256').read_text().split()[0],'matcher revision')
    for name,h in read(revision)['files'].items():require(fhash(ROOT/name)==h,'matcher file changed')
    pairs=EV/'two_cases.json'
    require(fhash(pairs)==(EV/'two_cases.sha256').read_text().split()[0],'unbound second matcher case')
    for name,h in read(pairs)['files'].items():require(fhash(ROOT/name)==h,'case file changed')
    resp=read(EV/'matcher_second.json')
    require([w['ok'] for w in resp['results']]==[True,True,False] and resp['expected']==roots[resp['case']]['type_hash'] and resp['decl']==roots[resp['case']]['decl_sha'],'matcher fixture')
    for case_id,case in zip((21515,21475),read(pairs)['cases']):
        a=read(EV/f'verification_resume_{case_id}.json')
        require(a['job']==case and a['source']==fhash(ROOT/'src/recover_pair.py') and a['verifier']==fhash(ROOT/'src/verify_tuples.py') and a['new_paid_calls']==a['network_calls']==0,'local case replay')
    receipt_version=EV/'empty_policy.json'
    require(fhash(receipt_version)==(EV/'empty_policy.sha256').read_text().split()[0],'no choice version')
    for name,h in read(receipt_version)['files'].items():require(fhash(ROOT/name)==h,'receipt file changed')
    cooldown=EV/'cooldown_policy.json'
    require(fhash(cooldown)==(EV/'cooldown_policy.sha256').read_text().split()[0],'cooldown amendment')
    for name,h in read(cooldown)['files'].items():require(fhash(ROOT/name)==h,'cooldown change')
    single=read(EV/'one_seat_policy.json')
    require(single['source']==fhash(ROOT/'src/single_missing.py') and single['guard']==fhash(ROOT/'src/ledger_receipts.py'),'single-seat version')
    require(single['authorised_slot']==['M153','rep_on4',5,3],'single-seat case')
    disputed=read(EV/'verification_resume_22215.json')
    require(disputed['source']==fhash(ROOT/'src/restore_disputed.py') and disputed['auxiliary']==fhash(EV/'dispute_22218.json'),'collateral check')
    trial=read(EV/'dispute_22218.json')
    require(trial['code']==fhash(ROOT/'src/m147_diagnostic.py') and trial['network_calls']==0 and trial['job']==disputed['job'],'collateral diagnostic')
    quoted=[];log=rows(LOG/'self_quotes.jsonl')
    for s in db.execute('select id,p,arm,r,i,request,reqsha from seats order by id'):
        p,a,r,i=[s[k] for k in ('p','arm','r','i')]
        src=json.loads(s['request']);q=roots[p]
        require(sha(src)==s['reqsha'],'wire hash')
        m0=src['messages'][1]['content']
        line=decl(q)
        require(m0.startswith('Target\n'+(q['opens']+'\n' if q['opens'] else '')+line+f'\nSeat {i}, round {r} of 5. '),'wrong target')
        if m0.count('theorem DtrGoal ')!=1:
            require(s['id']>amendment['after_id'] and r in (3,4,5),'unexpected repetition')
            source=db.execute("select id,answer from seats where p=? and arm=? and r=? and i=? and status='ok'",(p,a if r>3 else 'prefix',r-1,i)).fetchone()
            prev=parse(json.loads(source['answer'])['content'])
            history=trim(prev['proof'] or prev['justify'],380)
            require(m0.count(line)==m0.count('theorem DtrGoal ')==history.count(line)+1 and '\nLast own attempt\n'+history+'\nPrivate Lean feedback\n' in m0,'foreign echo')
            require(any(e['source']==source['id'] and e['request_sha']==s['reqsha'] and e['arm']==a and e['p']==p and e['i']==i and e['r']==r for e in log),'unaudited quote')
            quoted.append(dict(id=s['id'],p=p,arm=a,r=r,i=i,source=source['id'],request=s['reqsha']))
        require(not re.search(r'(?:stage2_pool|stage3_heldout|verified_witnesses|witness_lines|DTR_v[123]|FormalMATH|Lean.Workbook|miniF2F)',m0,re.I),'source metadata')
        visits[p]+=1;total+=1
        if a!='prefix':
            require(p in m['selected'],'unselected question')
            starts.setdefault((p,a),s['id'])
    require(set(visits)==names and total==ev['wire_checks'],'foreign or missing attempt')
    for kind,ids in [('main',m['selected']),('repeat',m['repeated'])]:
        for p in ids:
            actual=sorted([(k,a) for (target,a),k in starts.items() if p==target and phase(a)==kind])
            require([a for k,a in actual]==m['allocation'][p][kind],'arm order mismatch')
    db.close()
    receipt=read(EV/'inference_complete.json')
    require(receipt['plan']==fhash(DATA/'plan.json') and receipt['selection']==fhash(DATA/'selection.json'),'design lock')
    out=dict(status='PASS',attempts=total,questions=len(visits),frozen=320,admitted=len(m['selected']),repeats=len(m['repeated']),probe=0,stage3=0,
        same_seat_quotes=quoted,cooldown=fhash(cooldown),receipt_update=fhash(receipt_version),additional_cases=fhash(pairs),matcher_update=fhash(revision),io_update=fhash(extra),supplement=fhash(EV/'echo_amendment.json'),earlier_seals_stat=old,old_files_read_policy='stat only; no witness or held-out content used for verification',replay_sha=fhash(AUDIT/'request_replay.jsonl'),**ev)
    put(ANA/'InputIsolation.json',out);signal('L1',out)
if __name__=='__main__':run()
