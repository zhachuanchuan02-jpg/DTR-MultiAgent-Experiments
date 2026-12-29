"""Attach the reviewed (not blind) mathematical answer notes to the 86 started teams.
No proof grading. Notes are manual comparisons. Only the hashes, alignment, interval
lists and numerical algebraic identities below are machine-checked by this script.
Usage: python checks/ams_review.py AMS_ROOT EVIDENCE_DIRECTORY REFERENCE_DIRECTORY OUT.csv
"""
from pathlib import Path
from hashlib import sha256
from math import comb
import csv,sys,re
import duckdb
from audit_ams import REF,PIN,check

# Entries in saved assignment order within each problem. + denotes a complete answer.
notes={
'09p1':['无穷大与有限参考值不同','数值 3 偏小','数值 2 偏小','+整数 4 相同'],
'09p9':['+两项之差通分得到 1/[p(p−1)]，另有相同常数项','只给上下界，上界与答案相符但未给等式'],
'09p12':['只给 43 到 44 的界','+维数 44 相同','取 43 少一维'],
'09p25':['分数 1/5 不相同','取 0 不相同','所给区间以正确值为左端点，无确定答案','+分数 1/9 相同'],
'09p30':['两相邻整数之间未定','+对 s≥3，幂次、系数及常数项均相同','相同幂次项，常数项少一'],
'09p37':['在 d=8 取 7，题库取 5','在 d=8 取 6，题库取 5','+在全部 d≥8 均为 d−3','在 d=8 取 8，题库取 5'],
'09p41':['仅给未知性陈述','在 d=4、k=1 取 0，题库取 2','常数 1 在 d=4 不符','常数 0 在 d=4 不符','在 d=4、k=1 取 1，题库取 2','仅部分参数有确值，未覆盖 d=4、k=1','续跑同一候选，仍缺一般参数','+对任意题设 d、k 均为 d−2'],
'09p43':['数值 3 不同','数值 4 不同','+整数 2 相同','数值 1 不同'],
'09p48':['数值 2 不同','主张极限未定','+整数 3 相同'],
'10p11':['空集遗漏 19','下界 25 遗漏 19','+从 19 起且包含 19 的全体整数','下界 20 遗漏 19','下界 21 遗漏 19','多含 18','多含 7'],
'10p13':['空集，在 r=2 不符','在 r=2 漏掉 0','在 r=2 从 1/3 起，漏掉 0','在 r=2 漏掉 0','在 r=3 多含 0','在 r=3 漏掉 5/18','在 r=2 漏掉 0','+四段左端点为 0、5/18、7/32、2/(2r+1)，均闭合','在 r=2 漏掉 0'],
'10p15':['+按两类集合分别展开直积，Π 从 2 起，Σ 从 3 起','空集遗漏 Π 类 m=2'],
'10p22':['取无穷，与有限参考值不同','+参数 d 等于 5'],
'10p24':['取 g=4、b=(0,1)，参考为 −1 而非 0','+以题设 r 代入下标上界，均为非零分量最大下标的相反数'],
'10p28':['+按题面偶数 n≥10、奇数 n≥15，逐项对比模 4 的两段、模 5 的四段与系数'],
'10p29':['空集遗漏 1/2','上端点开，漏掉 1/2','+零端点开，二分之一端点闭','上端点降为 1/3，漏掉 1/2'],
'10p33':['取 2，不等于 3/2','+分数 3/2 相同'],
'10p38':['空集遗漏 1','从 3 起遗漏 1 和 2','+集合恰为全体正整数'],
'10p39':['第一集多 2，第二集少 2','第一集少 3','第一集多 2','两集都缺少元素','第一集少 3，第二集多 3','第一集多 2，第二集多 3','+第一集从 3 起，第二集仅含 2'],
'10p40':['遗漏 (3,3)','+两坐标均至少为 3，外层正整数约束冗余','遗漏 (3,3)','遗漏 (4,3)'],
'10p41':['区间多含 322','否认存在固定区间表示','+令 N=2^m，33 个步长为 2 的区间逐项相同','区间多含 310','区间多含 310'],
'10p42':['+楔和次序不影响类型，Moore 项和两类球面维度相同，重数按二项式展开','否认存在题库给出的楔和表示'],
'10p45':['+首尾两式相同，中段有理化后相同，分段临界点虽归属不同但函数值相同']
}
def rows(path):
    with Path(path).open(encoding='utf8',newline='') as f:return list(csv.DictReader(f))
def digest(s):return sha256(s.encode()).hexdigest()
def intervals(s):
    return re.findall(r'\[([0-9,N-]+)\]_2',s.replace('2^m','N').replace(' ',''))
def main():
    root,E,refdir,out=map(Path,sys.argv[1:5])
    teams={r['folder']:r for r in rows(root/'prover/results/full_system_teams.csv')}
    ref={}
    for mo,h in REF.items():
        p=refdir/(mo+'.parquet')
        check(sha256(p.read_bytes()).hexdigest()==h,'reference version')
        for i,a,src in duckdb.read_parquet(str(p)).project('problem_idx,answer,source').fetchall():
            ref[mo+'p'+str(i)]=(a,src)
    m=[];used=set()
    for t in rows(E/'ams_86.csv'):
        name=t['month']+t['problem'];rank=int(t['record_order'])
        label=notes[name][rank-1]
        assigned=teams[t['path']]['told']
        answer,src=ref[name]
        check(digest(assigned)==t['assigned_sha256'] and label.startswith('+')==(int(t['match'])==1),'disagreement or changed input: '+t['path'])
        check((name,rank) not in used,'same note twice');used.add((name,rank))
        if name=='10p41' and label.startswith('+'):
            check(intervals(assigned)==intervals(answer) and len(intervals(assigned))==33,'range test')
        m.append(dict(month=t['month'],problem=t['problem'],rank=rank,team=t['team'],node=t['node'],
            assigned_equivalent=int(label.startswith('+')),basis=label.lstrip('+'),archive_annotation=t['label'],
            comparison_scope='候选结论与题库答案对照，已见仓库标签，未评判证明',answer_source='https://arxiv.org/abs/'+str(src),
            state_url='https://github.com/agent-sciences/agent-management-science-results/blob/'+PIN+'/prover/'+t['path'].rsplit('/',1)[0]+'/state.json',
            reference_sha256=digest(answer),assigned_sha256=t['assigned_sha256']))
    check(len(used)==len(m)==len(teams)==sum(map(len,notes.values()))==86,'incomplete')
    check(len(notes)==23 and all(sum(x.startswith('+') for x in v)==1 for v in notes.values()),'coverage')
    # Two polynomial identities of degree <=4. Five distinct inputs suffice.
    for j in range(7,12):
        check(24*(comb(j,4)-comb(j,3))==j*(j-1)*(j-2)*(j-7),'sphere one')
        check(12*(1+2*j+4*comb(j,2)+4*comb(j,3)+2*comb(j,4))==j**4+2*j**3+11*j**2+10*j+12,'sphere two')
    for a in (0,1,2):
        s2=a*(3-2*a)
        check((1-2*a)**2+2*(1+s2)==3+2*a,'denominator')
        check((3+2*a)**2-16*s2==9*(1-2*a)**2,'middle branch')
    # At cutoff sqrt(a)=(4 sqrt(3)-2)/11, so 11a+4sqrt(a)=4.
    # Squaring z=(-2+4*sqrt(3))/11 gives a=(52-16*sqrt(3))/121.
    u,v,q=-2,4,11
    rational,radical=u*u+3*v*v,2*u*v
    check((rational,radical,q*q)==(52,-16,121),'cutoff square')
    check((11*rational+4*u*q-4*q*q,11*radical+4*v*q)==(0,0),'positive boundary root')
    with out.open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(m[0]));w.writeheader();w.writerows(m)
    print('Reviewed records checked against fixed hashes:',len(m),'; complete matches:',sum(x['assigned_equivalent'] for x in m))
if __name__=='__main__':main()

