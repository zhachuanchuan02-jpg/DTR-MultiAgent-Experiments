"""Planning arithmetic only. Check historical counts, never choose or generate a main task."""
from pathlib import Path
from collections import Counter
from math import comb
import json,csv
R=Path(__file__).resolve().parents[1]
def main():
    assert __debug__ and json.loads((R.parent/'GATE1_5_CLOSED').read_bytes())['closed']
    opt=json.loads((R/'analysis/planning.json').read_bytes())
    assert not opt['approved']
    with (R.parent/'data/pool_manifest.csv').open() as f:
        archive=[x for x in csv.DictReader(f) if x['split']=='held_out']
    assert Counter(x['stratum'] for x in archive)=={'A':8,'B':49,'C':29}
    # Existing topic labels only. No statement or answer is used for the costing exercise.
    discrete={'二阶差分恒零的数列','积型递推与开根','带权二项式求和'}
    number={'和积联立的整数筛选','指数同余的无穷多个解','互素与阶乘整除','逆元与平方的整数模数','阶乘之和等于二的幂','立方和的整除恒等式','双同余枚举因子'}
    analysis={'二次函数复合的值域','嵌套函数与线性负解','整数零和函数方程','变底对数线性系','函数平方根与奇平移','分段函数的逆像求和'}
    label=lambda t:'number' if t in number else 'discrete' if t in discrete else 'analysis' if t in analysis else 'alg'
    old=[x for x in archive if x['stratum']=='C']
    amounts=Counter(label(x['family']) for x in old)
    assert amounts==opt['current_C_counts_by_domain']
    src={k:dict(Counter(x['id'][0] for x in old if label(x['family'])==k)) for k in amounts}
    supp={}
    for tag,r in opt['options'].items():
        if not r:continue
        m,n,blocks=r['m'],r['n'],r['groups']
        assert sum(r['reuse_domains'].values())==r['reuse']
        for k in amounts:
            assert min(amounts[k],blocks*(1+(k=='analysis')))==r['reuse_domains'][k]
            assert sum(r['added'][k].values())+r['reuse_domains'][k]==2*blocks
        assert sum(d['C'] for d in r['added'].values())==r['add_C']
        assert sum(d['Bplus'] for d in r['added'].values())==r['add_Bplus']
        assert r['total_add']+r['reuse']==m and r['to_270']>=20
        # Potential source balance is an allocation objective, not a source-qualified list.
        target_main=m//2
        s0=Counter(x['id'][0] for x in old)
        # If a domain is oversubscribed compute source ranges, not an arbitrary subset.
        bounds={}
        for j in ['M','F']:
            lo=sum(max(src[k].get(j,0)+r['reuse_domains'][k]-amounts[k],0) for k in amounts)
            hi=sum(min(src[k].get(j,0),r['reuse_domains'][k]) for k in amounts)
            bounds[j]=[target_main-hi,target_main-lo]
        # Sampling-with-replacement computations are stress scenarios, not uncertainty intervals.
        points={}
        for p in [.25,.30,.35,.4,.5]:
            points[str(p)]=sum(comb(m,i)*p**i*(1-p)**(m-i) for i in range(n,m+1))
        supp[tag]=dict(hypothesis='balanced candidate origins conditional on clean supply',n=n,m=m,
            per_origin_target=target_main,new_origin_range=bounds,per_domain=2*blocks,admission_stress=points)
    info=dict(original=amounts,original_by_source=src,options=supp,selected_main_items=0)
    (R/'analysis/quota_check.json').write_text(json.dumps(info,indent=2)+'\n')
    print('Historical counts and quota sums verified',amounts,src)
if __name__=='__main__':main()
