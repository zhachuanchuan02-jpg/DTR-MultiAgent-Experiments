from collections import Counter
from common import *
from run_code_2x2 import ARMS,RUN,digest,pool_digest

def exact(vals):
    counts=Counter({0:1})
    for v in vals:
        new=Counter()
        for s,n in counts.items():
            new[s+v]+=n
            new[s-v]+=n
        counts=new
    return sum(n for s,n in counts.items() if abs(s)>=abs(sum(vals)))/2**len(vals)

def rate(a,n):
    return f'{a}/{n}（{a/n:.1%}）' if n else '无符合条件的样本'

def ok(x):return int(x['visible'] and x['regression'])

def statistics(rows):
    lines=[]
    n=len(rows)
    matrix=[[ok(r[a]) for a in ARMS] for r in rows]
    for arm in [*ARMS,'senior']:
        group=[r[arm] for r in rows]
        patches=[x for x in group if x['patch']]
        false=sum(x['visible'] and not x['regression'] for x in patches)
        passed=sum(x['visible'] for x in patches)
        lines.append(f"- {arm} 新旧全过 {rate(sum(map(ok,group)),n)}，伪硬占全部非空补丁 {rate(false,len(patches))}，占可见过关补丁 {rate(false,passed)}")
    for name,coeff,scale in [('FACT',(-1,-1,1,1),2),('TIP',(-1,1,-1,1),2),('交互',(1,-1,-1,1),1)]:
        vals=[sum(x*y for x,y in zip(r,coeff)) for r in matrix]
        lines.append(f'- {name} {100*sum(vals)/(scale*n):+.2f} 个百分点，双侧精确 p = {exact(vals):.8g}')
    bad=[m for m,r in zip(matrix,rows) if r['senior']['asset'] and r['senior']['visible'] and not r['senior']['regression']]
    lines.append('- 老手传出伪硬补丁的题中，假阳性污染率 '+rate(sum(a and not c for a,b,c,d in bad),len(bad))+'，反向翻盘率 '+rate(sum(c and not a for a,b,c,d in bad),len(bad)))
    return lines

def main():
    guard()
    tasks=load('pool24.json')
    lines=['# 路线 C 多文件修 Bug 小试','',f"已核验 {len(tasks)} 题。"+'、'.join(f'{k} {v} 题' for k,v in Counter(t['repo'] for t in tasks).items())+'。',
        '每题只跑选定的旧测试和上游新增回归用例。官方补丁修改至少两个业务文件，候选答案按测试表现计分。','']
    if Path('hidden/scores.json').exists():
        result=load('hidden/scores.json');f=load(RUN/'frozen.json')
        if (digest(f['rows'])!=f['sha256'] or f['sha256']!=result['sha256'] or
            set(result['scores'])!=set(f['rows']) or f['pool']!=pool_digest(tasks[:len(f['rows'])])):raise RuntimeError('score mismatch')
        lines+=statistics(list(result['scores'].values()))
    else:lines+=['**尚无完整盲评结果。** 新旧全过率、伪硬率、FACT、TIP、交互、精确 p 值、假阳性污染率和反向翻盘率均待测。']
    lines+=['','每题四组共用一份老手产出。FACT 和 TIP 分别对另一因素的两种状态取平均，交互是两种 TIP 状态下 FACT 收益之差。按题整体翻转差值符号，双侧计入平局。','',
    '伪硬指可见过关但未通过隐藏验收。污染和翻盘只看老手传出伪硬补丁的题，分别统计不传能过而只传 FACT 失败、以及相反的情况。这两种比例描述配对变化，不能单凭它们判定因果。']
    lines+=['','## 宿主机验证','',
            '在 Mac mini 项目目录、Codex 沙箱外运行 `python3 -B isolation.py --host-check`，应依次看到 `Seatbelt OK` 和 `pytest OK`。离线检查不执行 Seatbelt。',
            '盲评比对完整收集节点，预先排除上游基线已有的 skip 和 xfail，其余节点必须逐一通过。',
            '每次请求前检查最近六小时的 Codex 会话额度记录。临时会话可能不写入日志，记录有滞后风险。单席按回合完成事件累计输出，超过 6000 tokens 的回复作废并停席。']
    RUN.mkdir(exist_ok=True)
    (RUN/'report_code_2x2.md').write_text('\n'.join(lines)+'\n')
    print('\n'.join(lines[:6]))
if __name__=='__main__':main()
