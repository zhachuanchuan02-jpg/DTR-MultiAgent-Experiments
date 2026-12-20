"""Pure functions from frozen curate.py. No catalog access."""
import re,difflib
from common import sha
TACTICS="simp ring linarith nlinarith omega norm_num aesop decide positivity tauto".split()
def flat(text):return ' '.join(text.split())

def parse_decl(raw):
    stripped=re.sub(r'/-.*?-/|--[^\n]*','',raw,flags=re.S)
    match=re.fullmatch(r'\s*(?:import Mathlib\s+)?((?:open [^\n]+\s+)*)theorem (\S+)\s*(.*?)\s*:=\s*(?:by\s*)?(?:sorry\s*)?',stripped,re.S)
    if not match:return
    opens,name,stmt=match.groups()
    stmt=flat(stmt)
    if re.search(r'\b(?:sorry|admit|theorem|axiom|def|abbrev|set_option|answer|unsafe|run_\w+|putnam\w*)\b|[#`"$]|\b(?:19|20)\d\d\b',stmt,re.I):return
    if len(stmt)>670 or ' by ' in stmt:return
    depth=0
    for pos,char in enumerate(stmt):
        if char==':' and not depth:break
        depth+=int(char in '({[')-int(char in ')}]')
    else:return
    binders,goal=stmt[:pos].strip(),stmt[pos+1:].strip()
    args=[];depth=0
    for pos,char in enumerate(binders):
        if not depth and char in '({[':
            group=binders[pos+1:].split(':',1)[0].split()
            if not group or any(not re.fullmatch(r"[\w'₀-₉]+",arg) or arg=='_' for arg in group):return
            args.extend(group)
        depth+=int(char in '({[')-int(char in ')}]')
    if depth or len(args)!=len(set(args)):return
    return dict(name=name,opens=opens.strip(),binders=binders,goal=goal,args=args)

def shape(row):
    statement=flat(row['binders']+' : '+row['goal']).lstrip(' :')
    alpha=re.sub(r"(?<![.\w])[^\W\d_][₀-₉'0-9]*(?![.\w])",'@',statement)
    return [re.sub(r'\s+','',value) for value in (statement,alpha)]

def near(row,others):
    best=(0,'')
    for index,query in enumerate(shape(row)):
        matcher=difflib.SequenceMatcher(None,'',query,autojunk=False)
        for key,other in others.items():
            matcher.set_seq1(other[index])
            if matcher.real_quick_ratio()>best[0] and matcher.quick_ratio()>best[0]:best=max(best,(matcher.ratio(),key))
    return best

def accepted(row,result):
    return (sha(row)==result['seal'] and result['header']['ok'] and set(result['checks'])==set(TACTICS) and
            all(not proof['ok'] and proof['error'] and not re.search(r'^(body:|safety:|statement:|bad input)|unknown tactic|unknown identifier|unapproved axioms|target type changed|untrusted placeholder',proof['error'],re.I) for proof in result['checks'].values()))
