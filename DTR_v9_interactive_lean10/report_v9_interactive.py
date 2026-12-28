"""Compare only sealed rounds, with a separate denominator for Lean diagnostics."""
from collections import Counter
import re
import run_v9_interactive as x
from core import read, require, write, sha, fhash
from mathlib_search import INDEX, META

p=x.p
LOW=('T0_blank_on','T6_keep1_fact_only')
LABELS=('T0_low','T6_low','T6_high',*x.ARMS)


def diagnostic(c,res):
    if not res or res['ok'] or x.v.category(res) in ('empty','policy'):
        return
    msg=res['error']
    c['errors']+=1
    if re.search(r'Invalid field|lean.invalidField',msg,re.I):
        c['field']+=1
    elif re.search(r'Unknown (?:constant|identifier|namespace|declaration)|lean.unknownIdentifier',msg,re.I):
        c['name']+=1


def events(folder,live,snap,c):
    prev=[]
    for r in range(3,6):
        path=folder/f'r{r}.json'
        if not path.exists():
            require(live,'missing archive')
            return '进行中' if prev or folder.exists() else '未运行'
        obj=x.t6.check_sha(read(path),path.name)
        require(obj['parent']==sha(prev or snap),'round parent mismatch')
        prev=obj['items']
        require(len(prev)==4 or (live and prev[-1][0]['verified']),'partial round')
        for i,item in enumerate(prev,1):
            e=item[0]
            if live:
                log=x.t6.check_sha(read(folder/f'r{r}s{i}.json'),'seat')
                require(item==log['item'],'seat mismatch')
                failed=False
                for t in log['turns']:
                    action=t.get('action')
                    c[action]+=1
                    if action=='check' and 'feedback' in t:
                        diagnostic(c,t['feedback'])
                        failed |= t.get('kind')=='proof' and not t['feedback']['ok']
                c['rescued']+=int(failed and e['verified'])
                c['check_win']+=int(e['status']=='check_win')
                c['filter']+=int(e['filter'] in ('zero','fallback'))
                c['dispatch']+=bool(e['dispatch'])
                c['fills']+=bool(e['fills'])
                c['args']+=e['fills']=='apply_assumption' or bool(re.search(r'_\d+$',e['fills'] or ''))
                for key in ('direct','strict','loose'):
                    c[key]+=bool(e[key])
            if e['attempted']:
                diagnostic(c,e['full'])
            diagnostic(c,e['lemma'])
            c['seats']+=1
            if e['verified']:
                return f'胜 r{r}'
    return '未胜'


def report():
    info=read(META)
    require(fhash(INDEX)==info['sha256'],'index changed')
    baseline=read(p.ROOT/'baseline_v7_pilot30.json')
    high={line.split('|')[1]:line.split('|')[4].split('/')[0].strip()
          for line in (p.ROOT/'_ref_reports/report_high_probe10.md').read_text().splitlines()
          if line.startswith('|H')}
    counters=[Counter() for _ in LABELS]
    lines=['# v9 席内交互式 Lean 配对验证','',
           f"本地 Mathlib 索引共 {info['count']:,} 条，{info['bytes']:,} 字节（{info['bytes']/1e6:.2f} MB），构建耗时 {info['seconds']} 秒。",
           '指定源码目录缺失，索引由 Lean 4.33.1 从已编译 Mathlib 环境一次导出全名、类型与类型哈希。lemma 按 theorem 记录。','',
           '题序取 pilot30_cohort.json 前十题。low 逐席读取 _v7_min/run，胜负与 baseline_v7_pilot30.json 核对。T6_high 引自 _ref_reports/report_high_probe10.md 的 T6_fact_only_high 列。','',
           '|题号|'+'|'.join(LABELS)+'|','|---|'+'---|'*5]
    matrix=[]
    for q,snap,_ in x.cohort():
        pid=q['id']
        row=[]
        for j,arm in enumerate((*LOW,None,*x.ARMS)):
            if arm is None:
                row.append(high[pid])
                continue
            live=arm in x.ARMS
            folder=(p.OUT if live else p.REF/'run')/pid/arm
            status=events(folder,live,snap,counters[j])
            if not live:
                record=baseline[arm]['records'][pid]
                require(status==(f"胜 r{record['first']}" if record['win'] else '未胜'),'archive mismatch')
            row.append(status)
        matrix.append(row)
        lines.append('|'+pid+'|'+'|'.join(row)+'|')
    def score(col):
        n=sum(s.startswith(('胜','未胜')) for s in col)
        return f"{sum(s.startswith('胜') for s in col)}/{n}" if n else '—'
    lines+=['|胜题 / 已完成|'+'|'.join(map(score,zip(*matrix)))+'|','',
            '## API 报错与交互','',
            '统计 r3 起至首胜席的 FACT、PROOF 和交互 check 失败，排除未提交、安全拒收与内部骨架探测。Unknown Mathlib name 用未知常量、标识符、命名空间或声明近似，可能包含本地名称。变化按相对 T6_low 的百分点计算。high 缺少逐席错误。','',
            '|组别|失败数|Unknown Mathlib name|Invalid field|两类合计|变化|search|check|check 直接胜|check 救回题数|',
            '|---|---|---|---|---|---|---|---|---|---|']
    def ratio(c):
        return (c['name']+c['field'])/c['errors'] if c['errors'] else None
    base=ratio(counters[1])
    for j,(label,c) in enumerate(zip(LABELS,counters)):
        n=c['errors']
        def rate(k):
            return f"{c[k]}/{n} ({c[k]/n:.1%})" if n else '—'
        value=ratio(c)
        row=[str(n) if c['seats'] else '—',rate('name'),rate('field'),
             f'{value:.1%}' if n else '—', f'{100*(value-base):+.1f}' if n and base is not None else '—']
        row.extend(str(c[k]) if j>=3 and c['seats'] else '—' for k in ('search','check','check_win','rescued'))
        lines.append('|'+label+'|'+'|'.join(row)+'|')
    lines+=['','救回指同席整题 check 失败后修正并通过 check 或 submit，按题去重。仅纳入已封存轮次，横线表示无数据或不适用。','',
            '## T8_interactive 骨架统计','',
            '|退化过滤 first / zero 合计|有效派单|补洞 FACT 命中|其中带参数补洞 FACT 命中|语义直接依赖|严格续写|宽松续写|',
            '|---|---|---|---|---|---|---|']
    c=counters[-1]
    lines+=['|'+'|'.join(str(c[k]) if c['seats'] else '—' for k in
                         ('filter','dispatch','fills','args','direct','strict','loose'))+'|','',
            '均按席计。派单要求进入提示词。补洞要求回填通过且直接引用新 FACT。带参数命中统计 fills 中带参数个数后缀的策略及 apply_assumption，不推断自动化内部传参。直接依赖取终证常量。严格续写保留全部洞外片段及次序，宽松续写还接受至少两个相同局部命题。']
    out=p.OUT/'report_v9_interactive.md'
    write(out,'\n'.join(lines)+'\n')
    print(out)


if __name__=='__main__':
    report()
