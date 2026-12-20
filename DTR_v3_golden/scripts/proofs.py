"""Handwritten, offline proof witnesses. No access from a solver bundle."""
from verify import *
REF=ROOT/'offline/refs'
def read_proofs():
 data={}
 for f in sorted(REF.glob('*.txt')):
  for rec in re.split(r'(?m)^%% ',f.read_text().strip()):
   if not rec.strip():continue
   top,body=rec.rstrip().split('\n',1);j,*info=top.split()
   assert re.fullmatch('[MFTW][0-9]+',j) and j not in data,(j,f)
   proof='by\n'+'\n'.join('  '+s.rstrip() for s in body.splitlines() if s.strip())
   assert proof_safe(proof),(j,f)
   data[j]=(proof,info)
 return data
def all_data():
 q={}
 for l in ['local','extra','further','workbook','test']:
  f=WORK/(l+'.jsonl')
  if f.exists():q.update((x['id'],x) for x in rows(f))
 return q
def digest(q,proof):
 return sha(line([q['id'],request(q,'proof',proof),file_digest]))
def run(w,choice):
 allq=all_data();witness=read_proofs();p=WORK/'witness.jsonl'
 old={x['job_sha']:x for x in rows(p)} if p.exists() else {}
 cnt=collections.Counter();bad=[]
 with open(p,'a') as out:
  for j,(proof,info) in witness.items():
   q=allq[j];k=digest(q,proof)
   if choice and j not in choice:continue
   isnew=k not in old
   if isnew:
    t=time.monotonic();r=w.run(request(q,'proof',proof))
    r.update(id=j,job_sha=k,proof_sha=sha(proof),decl_sha=q['decl_sha'],checker_sha=file_digest,pass_check=passed(r,'proof'),seconds=round(time.monotonic()-t,4))
    out.write(line(r)+'\n');out.flush();cnt['new']+=1
   else:r=old[k]
   if r['pass_check']:cnt['ok']+=1
   else:
    msg=r.get('result',r).get('error',r.get('kind','unknown'))
    bad.append(j+' '+msg.replace('\n',' ')[:340])
    if isnew:print(bad[-1][:200],flush=True)
 (WORK/'repair.txt').write_text('\n'.join(bad)+'\n')
 print('RESULT',dict(cnt),'need repair',len(bad),flush=True)
def main():
 w=Worker()
 try:
  if sys.argv[1:]==['--interactive']:
   w.start();print('READY',flush=True)
   for ln in sys.stdin:
    ids=ln.strip().split()
    if ids==['exit']:break
    if not ids:continue
    try:run(w,[] if ids==['all'] else ids)
    except Exception as err:print('ERR',repr(err)[:220],flush=True)
  else:run(w,sys.argv[1:])
 finally:w.close()
if __name__=='__main__':main()
