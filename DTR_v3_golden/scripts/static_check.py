"""Independent path B: batch CLI, no worker, one kernel-checked identity on the entire quantified proposition."""
from common import *
from candidates import check_open
import subprocess
def static_source(items):
 out=[(LEAN/'Independent.lean').read_text()]
 for q in items:
  assert safe(full(q)) and check_open(open_lines(q)) and re.fullmatch('[MFWT][0-9]+',q['id'])
  n='DtrB_'+q['id'];sig=('∀ '+q['binders']+', ' if q['binders'] else '')+'('+q['goal']+')'
  out.append(f"section\n{open_lines(q)}\n#dtr_static {n} in theorem DtrGoal : ({sig}) → ({sig}) := id\nend\n")
 return '\n'.join(out)
def cli(items,basename,force=False):
 src=LEAN/(basename+'.lean');log=ROOT/'logs'/(basename+'.out');st=WORK/(basename+'.jsonl')
 content=static_source(items);records=[];stamp=sha(content)
 if force or not src.exists() or not log.exists() or file_sha(src)!=stamp:
  src.write_text(content)
  with log.open('w') as out:
   p=subprocess.run([str(LEAN/'runlean'),src.name],stdout=out,stderr=subprocess.STDOUT,cwd=LEAN,env={'PATH':'/usr/bin:/bin'})
  if p.returncode:print('CLI returned',p.returncode)
 lines=log.read_text()
 hits=re.findall(r'DTR_STATIC DtrB_([A-Za-z0-9]+) (\d+) #?\[([^\]]*)\]',lines)
 targets={q['id']:q for q in items};seen=set()
 for j,h,a in hits:
  x=targets[j];ax=[y.strip() for y in a.split(',') if y.strip()]
  assert j not in seen and set(ax)<=AX
  records.append(dict(id=j,type_hash=h,decl_sha=x['decl_sha'],axioms=ax,match=h==str(x['type_hash']),source_sha=stamp))
  seen.add(j)
 write_rows(st,records)
 wrong=[x['id'] for x in records if not x['match']]
 print(basename,len(records),'missing',len(targets.keys()-seen),sorted(targets.keys()-seen)[:10],'mismatch',len(wrong),wrong[:10],flush=True)
 if 'error' in lines or 'sorry' in lines or len(records)!=len(items) or wrong:raise ValueError('B path failed')
 return records
if __name__=='__main__':
 cli(list(rows(WORK/(sys.argv[1]+'.jsonl'))),sys.argv[2],True)
