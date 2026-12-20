from common import *
def summarize(name='screen',source='local'):
 hh={q['id']:q for q in rows(AUDIT/'history_all.jsonl')}
 done={r['id']:r for r in rows(WORK/'screen.jsonl') if r['op']=='type'}
 mismatch=[j for j in done if hh[j]['type_hash'] and hh[j]['type_hash']!=done[j].get('type_hash')]
 for j,r in done.items():
  if r['pass_check']:hh[j].update({k:r[k] for k in ['type_hash','type_alpha','type_shape']})
 print('history',len(done),'recovered',sum(bool(q['type_hash']) for q in hh.values()),'mismatch',len(mismatch),mismatch[:5])
 if len(done)==len(hh):write_rows(AUDIT/'history_checked.jsonl',hh.values())
 history=bank(hh.values())
 items=list(rows(WORK/(source+'.jsonl')))
 log={r['id']:r for r in rows(WORK/(name+'.jsonl')) if r['op']=='screen'}
 kept=[];c=collections.Counter()
 seen=bank([])
 for q in items:
  if q['id'] not in log:continue
  r=log[q['id']]
  if not r['pass_check']:
   k=r.get('kind','')
   if not k:k=next((t if v['kind']=='pass' else v['kind'] for t,v in r.get('tests',{}).items() if v['kind']!='fail'),'other')
   c[k]+=1;continue
  assert q['decl_sha']==r['decl_sha']
  q.update({k:r[k] for k in ['type_hash','type_alpha','type_shape']})
  if collision(history,q):c['history']+=1;continue
  if collision(seen,q):c['dup']+=1;continue
  register(seen,q);kept.append(q)
 print('progress',len(log),'/',len(items),dict(c),'eligible',len(kept),collections.Counter(q['domain'] for q in kept))
 write_rows(WORK/(source+'_passed.jsonl'),kept)
 for d in DOMAINS:
  (WORK/(source+'_'+d+'.txt')).write_text('\n'.join(show(q) for q in kept if q['domain']==d)+'\n')
if __name__=='__main__':summarize(*sys.argv[1:])
