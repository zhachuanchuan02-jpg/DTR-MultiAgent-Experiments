"""Build the Gate 1 numerical annex from checked, local records only."""
from common import *
from group_facts import read_csv
from statistics import mean
import numpy as np
def frac(x,y):
    if not y:return 'NA'
    return f'{x}/{y}（{100*x/y:.1f}%）'
def mark(b):
    return {'matched meter boundaries':'','allocated within posted windows':'†','includes pending':'‡'}[b]
def amount(r):
    return f"{float(r['amount_cny']):.4f}"+mark(r['basis'])
def val(n):return f"{int(n):,}"
def table(lines,headers,rows,left=1):
    lines.append('| '+' | '.join(headers)+' |')
    lines.append('| '+' | '.join([':---']*left+['---:']*(len(headers)-left))+' |')
    for r in rows:
        require(len(r)==len(headers),'table columns')
        lines.append('| '+' | '.join(str(x) for x in r)+' |')
    lines.append('')
def get():
    book=read_csv('cost_by_arm.csv')
    return book,{(r['q'],r['arm']):r for r in book}
def splitbook(rows):
    return {'前缀':[r for r in rows if r['arm']=='prefix'],
            '开通信三臂':[r for r in rows if r['arm'].startswith('on')],
            '关通信三臂':[r for r in rows if r['arm'].startswith('off')],
            '安慰剂':[r for r in rows if r['arm']=='placebo'],
            '单轮加测':[r for r in rows if r['arm'].startswith('cap_')],
            '全部':rows}
def annex():
    C=lambda k: read(ROOT/'analysis'/(k+'.json'))
    ledger=C('account');checks=C('receipts_audit');main=C('dashboard')
    calls=read_csv('calls.csv');book,amounts=get()
    ops=C('controls');audit=C('Gate1Audit');probe=C('cap_summary')
    diag=read_csv('path_diagnostics.csv');measure={(r['id'],r['arm']):r for r in diag}
    mechanisms={(r['id'],r['arm']):r for r in C('mechanisms')}
    metrics={(r['id'],r['arm']):r for r in C('metrics')}
    Q={r['id']:r for r in read(ROOT/'data/calibration.json')}
    lines=['# Gate 1 数值附录','', '本表只含本轮先导。所有费用单位为人民币，延迟单位为秒。账单的单次成功表示接口完成响应，完整证明通过才计为解题。对照实验的重复调用不会增加独立题数。','',
           '## 1 费用与用量','',
           f"费用起点 {ledger['opening']}，末次观测 {ledger['last']}，高水位增量 **{ledger['highwater_delta']:.4f}**。末次时间为 {ledger['last_utc']}。账户与本地记录核对了 {checks['completed_waves']} 批、{checks['tries']} 次请求，收到 {checks['success']} 条有效回复。每批都有事前和事后读数。失败的请求单列于 [failed.jsonl](../logs/failed.jsonl)。",'']
    if ledger['estimated_tail_cny']:
        lines+= [f"截至末次查询，高水位的结算窗口覆盖前 {ledger['posted_through']} 次成功调用。尚有 {len(calls)-ledger['posted_through']} 次已见 token 的响应没有对应的金额变动。按下述方法估计尾款 {ledger['estimated_tail_cny']:.5f} 元，合计约 {ledger['total_with_tail']:.4f} 元。带 ‡ 的金额与合计含这笔估计。",'']
    else:lines+=['末次金额已与全部成功调用的 token 窗口对齐。','']
    lines+=['每条请求的耗时从发送到收到响应，不含等待其他席、Lean 核验、对账与调度间隔。P90 为按调用线性插值的第 90 百分位。输入列为未命中缓存的 token，缓存为命中量。推理已含在输出内。合计只加未缓存输入、缓存与输出。','']
    seg=[]
    for g,s in splitbook(calls).items():
        a=sum(float(x['cny']) for x in s)
        ll=[float(r['latency_s']) for r in s]
        tag='‡' if any(x['call_basis']=='pending estimate' for x in s) else ''
        seg.append([g,len(s),f'{a:.4f}'+tag,f'{a/len(s):.5f}'+tag,f'{mean(ll):.2f}',f'{np.median(ll):.2f}',f'{np.quantile(ll,.9):.2f}']+
                   [val(sum(int(x[k]) for x in s)) for k in ('input','cache','output','reasoning','tokens')])
    table(lines,['段','调用','元','元/次','平均','中位','P90','输入','缓存','输出','推理','合计'],seg)
    fit=ledger['fit_cny_per_million'];counts={v:sum(a['call_basis']==v for a in calls) for v in ['singleton','token allocation','pending estimate']}
    lines+=['### 归属口径','',
        f"[/desk/v2/open/cost 的原始数值读数](../logs/billing.jsonl)中，累计金额存在 {ledger['delayed_reads']} 次向下跳动。按相对起点的新高取窗口边界，不累加所有正差。成功数和 token 先到，金额可能由下一批请求刷新。共 {ledger['fit_windows']} 个有金额的窗口，{ledger['corroborated']} 个窗口的末呼叫序号能与读数时或该批之前的成功数对上。逐项见[窗口表](../analysis/bill_windows.csv)。",'',
        f"表中无标记的整题或整臂费用为两端均能对齐时的累计金额差。含 † 的项跨越合并窗口，仅总窗口金额可观测。根据实测 token 在各自窗口内按比例分摊。服务没有逐调用金额字段。{counts['singleton']} 次对应独占窗口，{counts['token allocation']} 次按 token 分摊，{counts['pending estimate']} 次待结算估算。单次费用详见[逐条明细](../analysis/calls.csv)，不能将分摊值视作逐条实收。",'',
        f"窗口配准以累计用量初步定位，限制位置不得超过当时的成功调用数，再对增量窗口最小二乘拟合，并交叉核对调用数边界。每百万 token 的经验系数为未缓存输入 {fit['uncached']:.4f}、缓存输入 {fit['cached']:.4f}、输出 {fit['output']:.4f}。这组权重只作本次归属。固定对齐位置、逐个留出窗口后，绝对残差最大为 {ledger['window_loo_max_abs_cny']:.6f} 元。这个数度量拟合，无法证明窗口内每一笔的真实单价。另由[独立实现](../analysis/amount_check.json)仅用请求计数重建窗口，给出[按窗口计算的归属范围](../analysis/amount_bounds.csv)。这里假设各笔收费非负，尚未入账的单笔按 0.55 元预留，范围不代表统计置信区间。",'',
        '### 逐题与逐臂','',
        '按实际发送顺序。除最后的配额检查各 4 次，其余每行各 12 次。均价为行金额除以成功调用数。四舍五入可能使行和略有差别。','']
    T=[]
    for k in book:
        a=k['arm'];i=k['q'];isprobe=a.startswith('cap_')
        if isprobe:
            v=probe['settings'][a]['by_question'][i];n=v['full'];trunc=v['length']
        else:n=metrics[i,a]['wins'];trunc=metrics[i,a]['truncated']
        T.append([i,a,k['n'],n,trunc,amount(k),f"{float(k['per_call_cny']):.5f}"+mark(k['basis']),k['avg_s'],k['median_s'],k['p90_s'],val(k['input']),val(k['cache']),val(k['output']),val(k['reasoning']),val(k['tokens'])])
    table(lines,['题','条件','次','过证','截断','元','元/次','均秒','中位秒','P90秒','输入','缓存','输出','推理','总量'],T,2)
    lines+=['## 2 机制记录','',
        '过证按提交原命题的次数统计。私有与公开均按辅助引理提交次数统计。公开指通过发布检查，关通信臂仍生成候选卡，但不发给同伴。卡片的实际可见性另看公共板审计。不同命题按题内去空白、去冗余外括号后的字符串计。重复错误为同一运行中规范化首错再次出现的次数，每个错误簇第一次不计。签名由消息首行、细节或首个待证目标、出错代码行组成，去变量名与位置信息。分母只含有非空签名的失败。无完整证明、拒绝输入和截断单列，截断和提交可以重叠。','',
        '同错按每轮 6 对乘 3 轮计算。提及为正文或辅助证明点名可见同伴引理，跨席为成功证明项到较早同伴引理的直接依赖。旧错为前缀至少出现两次的严格签名。复现数是这些签名中在此后缀至少再出现一次的种类。空分母记 NA。','']
    mt=[]
    for x in diag:
        i,a=x['id'],x['arm'];m=mechanisms[i,a]
        mt.append([i,a,x['wins'],x['missing_proof'],x['private'],x['public'],x['distinct'],x['mentioned'],x['direct_peer'],x['direct_self'],
             (x['repeat']+'/'+x['errors']) if int(x['errors']) else 'NA',x['same']+'/18','—' if a=='prefix' else (x['pattern_hits']+'/'+x['old_patterns']) if int(x['old_patterns']) else 'NA'])
    table(lines,['题','条件','过证','缺正文','私有','公开','不同命题','提及','跨席','自用','重复/错误','同错','旧错复现'],mt,2)
    lines+=['[首错与截断](../analysis/first_errors.csv) · [引理](../analysis/facts.csv) · [证明项依赖](../analysis/proof_dependencies.csv) · [语义分组](../data/fact_review.tsv) · [分组复用](../analysis/group_reuse.csv)','',
            '## 3 工程对照','',
            '安慰剂与开通信全留配对。拼接按实际掩码逐席从关通信全留或全清抽取轨迹，与独立实跑的关通信半清比较。动作指 FACT、JUSTIFY、PROOF 去多余空白后的联合签名，未计公共提示和私人短记。初始相同动作含双空，同时列出双方有动作才比较的结果。座位一致表示三轮内至少一次过证的布尔值相同。A→B 为左端参考路径与右端实跑路径的团队成败。','']
    it=[]
    for a in read_csv('paired_diagnostics.csv'):
        if a['kind'] not in ('placebo','off_splice'):continue
        it.append([a['id'],a['kind'],a['mask'] if a['kind']=='off_splice' else '—',a['input4']+'/4',a['text4']+'/4',a['act4']+'/4',
                   a['entry_same_active']+'/'+a['entry_both'] if int(a['entry_both']) else 'NA',a['input']+'/12',a['act']+'/12',a['traj']+'/4',a['same_z']+'/4',a['ya']+'→'+a['yb']])
    table(lines,['题','对照','清空席','首轮请求同','首轮原文同','首轮动作同','非空动作同','请求同','动作同','路径同','座位同','A→B'],it,2)
    lines+=['[逐臂快照与配对摘要](../analysis/controls.json) · [首轮同席](../analysis/initial_actions.csv) · [全臂席位向量](../analysis/invariants.json)','',
        '## 4 单轮配额检查','',
        '每题四个第 4 轮全留请求。对照在原 on0、off0、placebo 中各有一次，三份同输入回复均保留，费用已经计入该臂。两次加测各四个席位。只改最大输出和请求的推理强度。观察单位是初始消息，不能当作额外独立题族。','']
    pt=[]
    for i in read(ROOT/'data/inspection.json'):
        for g,tag in [('control','low 2048'),('cap_low','low 4096'),('cap_medium','medium 4096')]:
            a=probe['settings'][g]['by_question'][i]
            label=mark(amounts[i,g]['basis']) if g!='control' else ''
            pt.append([i,tag,a['n'],a['length'],a['body'],a['full'],a['lemma'],f"{a['avg_cny']:.5f}"+label,f"{a['avg_s']:.2f}",val(a['reasoning']),val(a['output'])])
    table(lines,['题','设置','次','截断','交正文','过证','引理','元/次','均秒','推理','输出'],pt,2)
    lines+=['[同请求配额比较](../analysis/cap_diffs.csv) · [原始响应索引](../analysis/cap_responses.csv) · [逐项独立重验](../analysis/Gate1Audit.json) · [独立统计](../analysis/second_counts.json)','']
    (ROOT/'docs/GATE1_DATA.md').write_text('\n'.join(lines))
    print('annex',len(book),'billed rows',len(diag),'standard paths',len(calls),'receipts')
if __name__=='__main__':annex()
