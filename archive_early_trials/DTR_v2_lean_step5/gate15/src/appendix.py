from results import *
def table(lines,h,body):
    lines.append('| '+' | '.join(h)+' |')
    lines.append('| '+' | '.join([':---']+['---:']*(len(h)-1))+' |')
    for r in body:
        require(len(r)==len(h),'table width')
        lines.append('| '+' | '.join(map(str,r))+' |')
    lines.append('')
def ratio(a,b):
    return 'NA' if not b else f'{a}/{b}（{a/b:.1%}）'
def render():
    summary=data('summary');money=data('account');groups=data('semantic_groups');plan=data('planning')
    led=data('receipts_audit')
    pct=plan['fee'];prices=tab('cost_by_arm');rows=tab('trial_metrics');interval=data('amount_check')
    qmap={r['id']:r for r in groups['snapshots']}
    text=['# Gate 1.5 数值与复核附录','',
        '本表只含本轮全新八题。原始声明与顺序见[锁定题单](../data/pool_manifest.csv)，席位掩码及乱序见[预登记](../data/gate15_plan.json)。每行 12 次模型回复。席位向量按第 1 至 4 席从左至右排列，1 表示该席至少一次提交完整有效证明，过证和引理按通过次数计。正文是有 PROOF 栏且非空，完整正文另要求回复未因长度结束，进入 Lean 指通过语法安全与引理可见性过滤的提交。','',
        '## 1　题目、分支和实际费用','',
        '以下费用单位为元，耗时单位为秒。† 为跨合并窗口按用量分摊，‡ 含未结估计。无标记表示费用起止分别对齐账户金额窗口。请求时延从实际发送到收到回复，排除等待同伴、验证和账单间隔。','']
    calc={(v['q'],v['arm']):v for v in prices}
    def amt(row):return f"{float(row['amount_cny']):.4f}"+{'matched meter boundaries':'','allocated within posted windows':'†','includes pending':'‡'}[row['basis']]
    for prefix in [True,False]:
        x=[]
        for r in rows:
            if (r['arm']=='prefix')!=prefix:continue
            q=r['q'];a=r['arm'];c=calc[q,a]
            x.append([q,r['level'] if prefix else a,(r['reset'] or '—') if not prefix else ('是' if qmap[q]['selected'] else '否'),r['vector'],
                r['first'] or '—',r['full'],r['private']+'/'+r['public'],r['body'],r['noncut_body'],r['entered'],r['truncated'],f"{int(c['tokens']):,}",amt(c),c['avg_s'],c['p90_s']])
        text+=['### '+('前缀' if prefix else '真实后缀，按题内实跑顺序'),'']
        table(text,['题号','层' if prefix else '臂','入组' if prefix else '清空席','席位','首解轮','过证','私/公引理','正文','未截断正文','进 Lean','截断','tokens','元/臂','均秒','P90秒'],x)
    text+=['[逐调用](../analysis/calls.csv) · [逐臂](../analysis/cost_by_arm.csv) · [合并窗口归属范围](../analysis/amount_bounds.csv) · [原始费用](../logs/billing.jsonl)','',
        '## 2　对账与单价','',
        f"共 {led['completed_waves']} 个发送批次，{led['paired_meter_checks']} 批前后均有读数。共 {led['tries']} 次尝试、{led['success']} 条有效回复、{led['tries']-led['success']} 次失败。末次费用读数时间为 {money['last_utc']}。起始 121.1912 元，末次 {money['last']} 元。上一轮最后 4 次共 7,810 tokens 的账面估计为 0.0665 元，首次独立请求后账户增加 0.0666 元，按上一轮尾款分配。两轮合计从 109.5799 元起取高水位，不受这笔归属影响。",'',
        f"调整后本轮已显示 {money['highwater_delta']:.4f} 元。覆盖前 {money['posted_through']} 条，本轮仍有 {money['call_count']-money['posted_through']} 条缺独立金额变动，拟合尾款 {money['estimated_tail_cny']:.5f} 元。合计约 {money['total_with_tail']:.4f} 元。两轮合计约 {money['project_with_tail']:.4f} 元，按未结每条另预留 0.55 元计算，合计占用 {money['project_reserved']:.4f} 元。",'',
        f"按金额与用量配准的 {interval['positive_high_water_windows']} 个窗口，经独立请求计数核对 {interval['independently_aligned']} 个。窗口按累计金额高水位切分，金额回退 {money['delayed_reads']} 次。以未缓存输入、输出与缓存输入解释窗口金额，按窗口总额归一分配。留一窗口误差最大 {money['window_loo_max_abs_cny']:.6f} 元。价格拟合只用于分配与尾款估计，单条费用不是服务端逐笔收据。明细表中百分位数按线性插值计算。",'']
    h=[]
    for k,v in pct.items():
        d=plan['fee_direct_only'].get(k)
        h.append([k,v['n'],f"{v['total']:.4f}",f"{v['mean']:.4f}",f"{v['median']:.4f}",f"{v['p90']:.4f}",d['n'] if d else 0,f"{d['mean']:.4f}" if d else 'NA',f"{d['p90']:.4f}" if d else 'NA'])
    table(text,['段/臂','数量','合计','均值','中位数','P90','两端对齐数','对齐均值','对齐P90'],h)
    text+=['[金额窗口](../analysis/bill_windows.csv) · [调用次数独立复核](../analysis/amount_check.json) · [账单合计](../analysis/account.json) · [在途预留](../logs/reservations.jsonl)','',
           '## 3　冻结命题与复用','',
           '旧板指进入第 4 轮时载荷可见的卡片。另查第 1、2 轮提示及已撤下的第 3 轮重复内容。只把本题中有实际证明作用的命题列为非平凡项。earlier 表示曾公开但在冻结旧板上已经不再明示。unique 表示进一步剔除历史公开内容后保留的命题。target 表示仅重述目标，trivial 表示常量、直接条件或平凡计算。public 组与已核旧板命题重合，tip 组与冻结提示含义相同。人工语义判断对应的形式证书逐项列出。','']
    group_rows=[]
    for q in groups['snapshots']:
        for g in q['grouped']:
            group_rows.append([q['id'],g['aliases'],g['status'],g['certificates'],g['reason'].replace('|','∣')])
    table(text,['题','命题编号','类别','证书','判断依据'],group_rows)
    text+=['[实际命题](../analysis/prefix_facts.csv) · [分组对](../analysis/prefix_pairs.csv) · [提示审核](../data/tip_decisions.tsv) · [Lean 证书](../lean_env/Gate15Semantics.lean) · [运行结果](../analysis/semantic_lean.json)','',
        '同一命题在多个席位或多轮出现只计一个组。组与实际重放臂交叉构成分母。只要任一持有人未被清空就有条件可达。分子只计经过验证的后续不同命题或整题证明项实际依赖原证据，同一机会多次使用仍计一。仅提及 ID、重新证明同一命题、口头采用策略均不计。全清臂若无持有人，记为全臂分母中的未复用，条件分母为零。','']
    v=data('vlr');rr=[]
    for key,lab in [('frozen','冻结时旧板外候选'),('hard','旧板外再排除单策略可证'),('strict','旧板外再排除历史公开'),('all_private','所有含私有提交的组，含平凡和公开项')]:
        for arm,w in [('全部',v[key]['overall'])]+list(v[key]['by_arm'].items()):
            rr.append([lab,arm,w['raw'],ratio(w['numerator'],w['denominator']),ratio(w['numerator'],w['accessible']),w['full']])
    table(text,['口径','条件','有命名依赖的机会','全臂 VLR','可达 VLR','用于整题'],rr)
    text+=['[命名依赖](../analysis/proof_dependencies.csv) · [逐组机会](../analysis/reuse_opportunities.csv) · [逐边复核](../data/reuse_review.tsv) · [依赖复算](../analysis/trace_audit.json)','',
        '## 4　工程一致性','',
        '独立通道重建目标与辅助命题闭包，新进程逐项编译，检查参数应用和公理集合。另一个程序从有效回复与洁净结果编号重建各题成败、席位向量、截断和用量。所有试验共享 Lean 可信内核。手写的八题可证性见证与命题比较测试均不计入模型成绩。','',
        '[原始请求重建](../analysis/inputs_audit.json) · [纯命令行重验](../analysis/Gate15Audit.json) · [独立汇总](../analysis/second_counts.json) · [题源质控](../analysis/source_witness.json) · [关闸测试](../analysis/closed_check.json)','']
    import notes
    text+=notes.render(table,ratio)
    (ROOT/'docs/MEASURED.md').write_text('\n'.join(text))
if __name__=='__main__':render()
