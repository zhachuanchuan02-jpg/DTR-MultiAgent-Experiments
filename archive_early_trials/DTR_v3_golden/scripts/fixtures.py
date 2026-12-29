from verify import *
def review():
 f=ROOT/'logs/smoke.out'
 x=[json.loads(a[11:]) for a in f.read_text().splitlines() if a.startswith('DTR_RESULT ')]
 assert len(x)==9
 j=list(rows(LEAN/'smoke.jsonl'))
 m=next(y for y in rows(AUDIT/'history_all.jsonl') if y['id']=='M007')
 actual=[passed(r,p['op']) for r,p in zip(x,j)]
 assert actual==[True,True,False,False,False,False,False,False,False] and x[0]['type_hash']==m['type_hash']
 assert x[5]['result']['error'].startswith('unapproved axioms') and x[8]['tests']['simp']['ok']
 assert all(not proof_safe(j[i]['proof']) for i in (2,3,5,6))
 names=['v2_type_eight_failures','ring_proof','sorry','admit','false_rfl','extra_axiom','extra_command','unknown_identifier','simp_trivial']
 dump(AUDIT/'fixtures.json',dict(worker_sha=file_digest,inputs=file_sha(LEAN/'smoke.jsonl'),log=file_sha(f),checks=[{'case':a,'admitted':b,'as_expected':True}for a,b in zip(names,actual)]))
 print('fixtures',len(actual),'passed')
if __name__=='__main__':review()
