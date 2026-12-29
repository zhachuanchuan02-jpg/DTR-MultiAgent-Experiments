"""Replay v2 indexing exactly, including rejected screened IDs. No v2 code executed."""
from common import *
MINI='57fd247dd3539ce91e6c9659d00490c5b473b4d1aafae53f46455c92419b8850'
FORM='4497c68a209c0591b58283257156876873ea800ab10649965c071c25100a22c9'
def mini(file,tag='M'):
 content=file.read_text()
 theorems=[(k,s) for k,s in re.findall(r'(?ms)^theorem\s+(\S+)(.*?)\s*:=\s*by\s+sorry\b',content) if '.variants.' not in k]
 if tag=='M':assert len(theorems)==244
 for i,(name,s) in enumerate(theorems,1):
  yield f'{tag}{i:03d}',name,s,s.replace('answer(','('),('miniF2F-Valid' if tag=='M' else 'miniF2F-Test'),'',''
def formal():
 data=json.load(open(V2/'data/FormalMATH_all.json'))
 assert len(data)==5560
 for i,x in enumerate(data):
  raw=x['autoformalization']
  if not isinstance(raw,str):continue
  m=re.fullmatch(r'\s*import Mathlib\s+((?:(?:open (?:scoped )?[\w. ]+)\s+)*)theorem\s+(\w+)\s*(.*?)\s*:=\s*by\s*',raw,re.S)
  if m:
   yield f'F{i:04d}',m[2],raw,m[3],'FormalMATH-All',x['source'],m[1].strip()
def build(items):
 for j,name,raw,s,source,sub,opens in items:
  args=parse_statement(s)
  if not args:continue
  q=dict(id=j,src_name=name,raw_sha=sha(raw),source=source,subset=sub,opens='',**args)
  if opens:q['original_opens']=opens
  yield stamp(q)
def main():
 files={}
 def track(p):
  fp=V2/p;files[str(p)]=file_sha(fp);return fp
 man={};scr={};origin=collections.defaultdict(list)
 for pref in ['data/','gate15/data/','stage2/data/']:
  assert file_sha(track(pref+'Valid.lean'))==MINI and file_sha(track(pref+'FormalMATH_all.json'))==FORM
  for q in csvrows(track(pref+'pool_manifest.csv')):
   j=q['id'];origin[j].append(pref+'pool_manifest.csv')
   if j in man:
    assert all(man[j][k]==q[k] for k in ('src_name','raw_sha','decl_sha','alpha_sha','skeleton_sha','type_hash'))
   man[j]=q
 for name in ['data/screen','data/formal_screen','gate15/data/probe_screen','stage2/data/screen','stage2/data/screen2']:
  for q in rows(track(name+'.jsonl')):
   j=q['id'];origin[j].append(name+'.jsonl')
   if j in scr:
    assert scr[j]['decl_sha']==q['decl_sha']
    if scr[j].get('type_hash') and q.get('type_hash'):assert scr[j]['type_hash']==q['type_hash']
   if j not in scr or q.get('type_hash'):scr[j]=q
 assert len(man)==187 and len(scr)==647 and man.keys()<=scr.keys()
 source=list(build(mini(V2/'data/Valid.lean')))+list(build(formal()))
 orig={q['id']:q for q in source}
 assert not scr.keys()-orig.keys(), list(scr.keys()-orig.keys())[:15]
 hist=[]
 for j,v in sorted(scr.items()):
  x=orig[j];assert x['decl_sha']==v['decl_sha'],j
  y=dict(x,type_hash=v.get('type_hash'),in_manifest=j in man,origin_files=origin[j])
  if j in man:
   for k in ('decl_sha','binders','goal','raw_sha','src_name','alpha_sha','skeleton_sha','type_hash'):
    assert str(y[k])==man[j][k],(j,k,y[k],man[j][k])
  hist.append(y)
 write_rows(AUDIT/'history_all.jsonl',hist)
 write_csv(AUDIT/'history_187.csv',[q for q in hist if q['in_manifest']],['id','source','src_name','decl_sha','type_hash','alpha_sha','skeleton_sha','raw_sha','binders','goal','origin_files'])
 stats={'manifest_union':len(man),'screen_union':len(scr),'log_rows':sum(len(x) for x in origin.values())-216,'historical_type_available':sum(bool(x.get('type_hash')) for x in hist),'hashes':files}
 dump(AUDIT/'history_inputs.json',stats)
 write_rows(WORK/'source_local.jsonl',source)
 print({k:v for k,v in stats.items() if k!='hashes'})
 print('parseable',collections.Counter(q['source'] for q in source))
 print('unseen valid',len([q for q in source if q['id'].startswith('M') and q['id'] not in scr]))
if __name__=='__main__':main()
