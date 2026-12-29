"""Freeze the statements submitted to the two independent compilers."""
from review import *
def prepare(trial=False):
 a=eligible()
 by_dom=collections.Counter(q['domain'] for q in a.values())
 print(len(a),dict(by_dom),flush=True)
 if not trial:assert by_dom=={d:104 for d in DOMAINS}
 b=bank([*rows(AUDIT/'history_checked.jsonl'),*rows(AUDIT/'history_recovered.jsonl')])
 for j in sorted(a):
  q=a[j]
  assert not collision(b,q),(j,collision(b,q))
  register(b,q)
 keep=lambda q:{k:v for k,v in q.items() if k not in {'proof','n','score'}}
 xs=[keep(a[j]) for j in sorted(a)]
 write_rows(WORK/('preliminary.jsonl' if trial else 'selected.jsonl'),xs)
 if not trial:write_rows(WORK/'proof_final.jsonl',[dict(q,proof=a[q['id']]['proof']) for q in xs])
if __name__=='__main__':prepare('--trial' in sys.argv)
