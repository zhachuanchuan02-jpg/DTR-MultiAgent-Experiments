"""Audits the locked inventory against the offline distribution files.
No original proof or solution text is read into any model payload.
"""
from pathlib import Path
import re,hashlib,json,csv,collections
R=Path(__file__).resolve().parents[1];D=R/'data'
def h(s):return hashlib.sha256(s if isinstance(s,bytes) else s.encode()).hexdigest()
def js(p):return json.loads(p.read_bytes())
def jin(p):return js(D/p)
def main():
    if not __debug__:raise RuntimeError('do not disable tests')
    manifest=jin('gate1_plan.json')
    assert h(json.dumps(manifest,ensure_ascii=False,sort_keys=True,separators=(',',':')))==(D/'gate1_plan.sha256').read_text().strip()
    for k,v in dict(manifest['inputs_sha'],**{'pool_manifest.csv':manifest['pool_sha'],'calibration.json':manifest['pilot_sha'],'held_out.json':manifest['reserve_sha']}).items():
        assert h((D/k).read_bytes())==v
    cq=jin('calibration.json');reserved=jin('held_out.json');q=cq+reserved
    assert len(cq)==14 and len(reserved)==86
    assert [a['id'] for a in cq]==manifest['order'] and {a['id']:a['decl_sha'] for a in cq}==manifest['calibration']
    for k in ('id','family','decl_sha','raw_sha','type_hash','alpha_sha','skeleton_sha'):
        assert len({a[k] for a in q})==100
    screen={};flags=collections.Counter()
    for s in ['screen.jsonl','formal_screen.jsonl']:
        for line in (D/s).read_text().splitlines():
            z=json.loads(line)
            assert z['id'] not in screen
            screen[z['id']]=z
            reason='pass' if z['eligible'] else 'invalid' if not z['static'] else next(k+'_'+v['status'] for k,v in z['tests'].items() if v['status']!='fail')
            flags[reason]+=1
    assert len(screen)==369
    assert set(screen)==set((D/'shortlist.txt').read_text().split())
    form=jin('FormalMATH_all.json')
    mini=(D/'Valid.lean').read_text()
    sum_answer=0
    def nw(t):return ''.join(t.split())
    review=js(R/'analysis/static_second.json')
    assert not review['unexpected_axioms'] and review['returncode']==0 and review['questions']==review['static']==100
    plain=(R/'lean_env/PoolStatic.lean').read_text()
    assert h(plain)==review['source_sha'] and h((R/'logs/static_second.log').read_bytes())==review['log_sha']
    for a in q:
        key=a['id'];name=a['src_name']
        if key.startswith('M'):
            pat=r'^theorem\s+'+re.escape(name)+r'(?=\s)(.*?)\s*:=\s*by\s+sorry\b'
            candidates=re.findall(pat,mini,flags=re.M|re.S)
            assert len(candidates)==1 and '.variants.' not in name
            orig=candidates[0];body=orig.replace('answer(','(')
            sum_answer+=int(orig!=body)
        else:
            v=form[int(key[1:])];orig=v['autoformalization']
            assert v['compiler_feedback_bool'] and v['source']==a['source']
            assert orig.count('theorem ')==1
            raw=orig.split('theorem '+name,1)[1]
            assert re.search(r':=\s*by\s*$',raw)
            body=raw.rsplit(':=',1)[0]
        assert h(orig)==a['raw_sha'] and nw(body)==nw(a['binders']+':'+a['goal']),key
        stmt='theorem DtrGoal '+a['binders']+' : '+a['goal']+' := by'
        assert h(stmt)==a['decl_sha']==screen[key]['decl_sha']
        assert 'def PoolProp_'+key+' '+a['binders']+' : Prop := ('+a['goal']+')' in plain
        assert screen[key]['type_hash']==a['type_hash'] and screen[key]['eligible']
        assert len(screen[key]['tests'])==8 and all(v['status']=='fail' for v in screen[key]['tests'].values())
        assert a['split']==('calibration' if a in cq else 'held_out')
    seen=set();tasks=0
    target={a['id']:'Target\ntheorem DtrGoal '+a['binders']+' : '+a['goal']+' := by\n' for a in cq}
    for p in (R/'logs/calls').glob('*/*/*.json'):
        s=js(p)['request']['messages'];i=p.parent.parent.name
        assert i in target and len(s)==2 and s[1]['content'].startswith(target[i])
        assert all(a['src_name'] not in s[1]['content'] for a in q)
        seen.add(i);tasks+=1
    assert seen==set(target)
    result=dict(locked_inputs=True,selected=100,screened=len(screen),results=dict(flags),
                normalized_answer_wrappers=sum_answer,source_match_count=len(q),distribution=dict(collections.Counter(a['id'][0] for a in q)),
                partitions_disjoint=True,n_sent=len(seen),held_out_sent=0,request_count=tasks,static_policy=review['checks_per_problem'])
    (R/'analysis/source_check.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
if __name__=='__main__':main()
