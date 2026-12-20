"""Static flags on a specific FormalMATH release. No Lean execution or semantic judgments.
Usage: python -B checks/screen_formal.py FormalMATH_all.json output_dir
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import sys,json,csv,re
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'design'))
from make_plan import digest,ensure
PIN='8eea2550f174ce8b95444334da18a7473c2d169c'
SHA='4497c68a209c0591b58283257156876873ea800ab10649965c071c25100a22c9'
DECL=re.compile(r'(?m)^(theorem|lemma)\s+([^\s:({]+)')
def raw(s):return sha256(s.encode()).hexdigest()
def norm(s):return raw(re.sub(r'\s+',' ',s).strip())
def screen(datafile,out):
    data=Path(datafile).read_bytes()
    ensure(sha256(data).hexdigest()==SHA,'unrecognized release')
    source=json.loads(data)
    ensure(len(set(x['theorem_names'] for x in source))==len(source)==5560,'unexpected record count')
    text_keys=Counter();formal_keys=Counter();index=[];matches=set()
    mini=Path(__file__).resolve().parents[1]/'design/candidate_frame.csv'
    with mini.open(encoding='utf-8',newline='') as f:
        pilot={r['goal_text_hash']:r['source_id'] for r in csv.DictReader(f)}
    for pos,entry in enumerate(source):
        uid=entry['theorem_names'];v=entry['autoformalization'];title=entry['refined_statement']
        declarations=DECL.findall(v);h=norm(DECL.sub(r'\1 T',v));t=norm(title)
        text_keys[t]+=1;formal_keys[h]+=1
        tail=re.search(r':=\s*by\s*\Z',v)
        ensure(tail is not None,'unexpected suffix')
        goal=''
        if len(declarations)==1:
            goal=raw(re.sub(r'\s+','',v[DECL.search(v).end():tail.start()]))
        match=pilot.get(goal,'')
        if match:matches.add(match)
        row=dict(row_index_zero_based=pos,source_id=uid,source=entry['source'],
                 theorem_or_lemma_count=len(declarations),
                 literal_id_is_declaration=int(len(declarations)==1 and declarations[0][1]==uid),
                 def_at_line_start=int(bool(re.search(r'(?m)^def\b',v))),
                 sorry_token=int(bool(re.search(r'\bsorry\b',v))),
                 has_false_token=int(bool(re.search(r'\bFalse\b',v))),
                 vendor_feedback_true=int(entry['compiler_feedback_bool'] is True),
                 informal_key=t,formal_key=h,goal_key=goal,pilot_exact_text_id=match)
        index.append(row)
    index.sort(key=lambda x:digest('frame',x['source_id']))
    for j,r in enumerate(index,1):
        r.update(informal_group_size=text_keys[r['informal_key']],formal_group_size=formal_keys[r['formal_key']],
                 status='UNSCREENED',rank_all_raw=j)
    counts=dict(revision=PIN,sha256=SHA,bytes=len(data),rows=len(source),
       vendor_feedback_true=sum(r['vendor_feedback_true'] for r in index),
       by_source=dict(Counter(r['source']for r in index)),
       by_single_line_declaration_count=dict(Counter(r['theorem_or_lemma_count'] for r in index)),
       no_theorem_has_def=sum(r['def_at_line_start'] for r in index if not r['theorem_or_lemma_count']),
       id_equals_only_declaration=sum(r['literal_id_is_declaration'] for r in index),
       sorry_token_rows=sum(r['sorry_token'] for r in index),
       sorry_and_nonsingle=sum(r['theorem_or_lemma_count']!=1 and r['sorry_token'] for r in index),
       single_no_sorry=sum(r['theorem_or_lemma_count']==1 and not r['sorry_token'] for r in index),
       exact_text_matches_mini_rows=sum(bool(r['pilot_exact_text_id']) for r in index),
       matched_mini_source_ids=len(matches))
    for key,idx in (('informal',text_keys),('formal',formal_keys)):
        counts[key]=dict(unique_signatures=len(idx),repeated_groups=sum(n>1 for n in idx.values()),
                         rows_in_repeated_groups=sum(n for n in idx.values() if n>1))
    dest=Path(out);dest.mkdir(exist_ok=True,parents=True)
    with (dest/'formal_frame.csv').open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=['rank_all_raw']+[k for k in index[0] if k!='rank_all_raw'])
        w.writeheader();w.writerows(index)
    (dest/'formal_screen.json').write_text(json.dumps(counts,indent=2,sort_keys=True)+'\n')
    print(json.dumps(counts,ensure_ascii=False))
if __name__=='__main__':screen(*sys.argv[1:3])

