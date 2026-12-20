from common import *
import csv
def write_csv(path,rs,columns=None):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=columns or list(rs[0]),lineterminator='\n')
        w.writeheader()
        for r in rs:w.writerow({k:(canonical(v) if isinstance(v,(list,tuple,dict))else v)for k,v in r.items()})
def table(p):
    with Path(p).open()as f:return list(csv.DictReader(f))
def public(d,*drop):return {k:v for k,v in d.items()if k not in drop}
