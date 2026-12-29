from pathlib import Path as P
import csv,json,re,os,hashlib,math,sys
from pypdf import PdfReader
from PIL import Image
def offline(event,args):
 if event.startswith('socket.') or event in ('subprocess.Popen','os.system','os.posix_spawn'):raise RuntimeError('offline')
sys.addaudithook(offline)
def sha(p):
 h=hashlib.sha256()
 with P(p).open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
B=P('option_b');R=P('recovery_22482');H=B/'SHA256SUMS';i0=R/'SHA256SUMS';i1=B/'PRIOR_RELOCATED.sha256'
def verify(p):
 ll=p.read_text().splitlines()
 for line in ll:assert line[64:66]=='  ' and sha(line[66:])==line[:64],line[66:]
 return len(ll)
assert sha(i0)=='8ef27056b8722dcf6e48bb72a024242df487544d1d77aa79782b3b3847500bdc'
assert i0.read_text().replace('  ../MAIN_STEP5_REPORT.md','  option_b/previous/MAIN_STEP5_REPORT.md').replace('  ../STAGE3_PRIOR_PLAN.md','  option_b/previous/STAGE3_PRIOR_PLAN.md')==i1.read_text()
assert verify(i1)==8433
zipfile=P('work/receipt_recovery/partial_recovery.zip')
assert sha(zipfile)=='98414e2485f2975e90037cc76639b302d538759853e9dd2ce9a0f2b1c63728a1'
assert not any(os.path.lexists(x) for x in ['runtime_mount','MAIN_STEP5_CLOSED','evidence/inference_complete.json'])
assert P('lean_env').is_dir() and not P('lean_env').is_symlink()
assert all(sha(P('lean_env')/n)==h for n,h in json.load(open('evidence/runtime_location.json'))['launcher_files'].items())
docs=list(map(P,['../MAIN_STEP5_REPORT.md','../STAGE3_PRIOR_PLAN.md','OPTION_B_ACCEPTANCE.md']))
d=json.load(open(B/'results.json'));o=d['outcomes'];aa=d['arms']
assert 'SCOPE: '+d['scope'] in docs[2].read_text()
assert d['binding']==hashlib.sha256(json.dumps(o,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()==json.load(open(R/'OutcomesPartial.json'))['first_sha']
def rows(n):return list(csv.DictReader(open(B/'tables'/(n+'.csv'))))
data=rows('outcomes');first={t['p']:t for t in data if t['group']=='primary'};rep={t['p']:t for t in data if t['group']=='repeat'}
assert (len(first),len(rep))==(150,15) and set(rep)==set(d['rep']) and set(d['exclusions'])<=set(first)-set(rep)
assert sum(first[p][a]!=v[a] for p,v in rep.items() for a in aa)==22
assert sum(int(v['wins'])for v in first.values())==554
assert len(rows('primary_arms'))==1500 and len(rows('cv_folds'))==30
main=docs[0].read_text()
for a in aa:
 n=sum(int(t[a]) for t in first.values())
 assert n==o['main'][a] and f'| {a} | {n} | {100*n/150:.2f}% |' in main
 for t in rows('primary_arms'):
  if t['arm']==a:assert t['solved']==first[t['p']][a]
for j in ('0','4'):
 diff=[int(t['on2'])-int(t['on'+j]) for t in first.values()]
 w=diff.count(1);l=diff.count(-1)
 assert sum(math.comb(w+l,x) for x in range(l+1))/2**(w+l)==o['exact'][j][3]
for t in d['mechanism']:
 assert t['net']==t['gain']-t['harm'] and t['d0']==t['comp0']+t['net'] and t['d4']==t['comp4']+t['net']
 assert o['main'][t['arm']]==150-t['bothfail']+t['R']-t['L']
figs=sorted(P('figures').glob('option_b_*.pdf'));assert len(figs)==4
for p in figs:
 pdf=PdfReader(p);assert len(pdf.pages)==1 and '15/18 完整重复块' in pdf.pages[0].extract_text()
 with Image.open(p.with_suffix('.png')) as im:assert im.size==(3100,1920);im.verify()
 assert str(p) in main and str(p.with_suffix('.png')) in main
files=[i0,zipfile,*docs,P('DISPATCH_STOPPED'),P('PROTOCOL.md'),P('control/DECISIONS.md'),P('src/control.py'),*figs,*[p.with_suffix('.png') for p in figs]]
files.extend(p for p in B.rglob('*') if p.is_file() and p!=H and 'mpl' not in p.parts)
if '--publish' in sys.argv:
 H.write_text(''.join(sha(p)+'  '+str(p)+'\n' for p in sorted(set(files))))
links=0
for p in docs:
 x=p.read_text();assert '§' not in x and x.count(chr(96)*3)%2==0
 for u in re.findall(r'\]\(([^)]+)\)',x):
  assert (p.parent/u).exists(),u
  links+=1
assert verify(H)==len(set(files))
print('PASS prior=8433, protected zip, launcher=5, stop, primary=1500, repeats=150, p20/p24, decomposition, figures=4x2, folds=30, links=',links,'release=',len(set(files)))
print('SHA256',sha(H))
