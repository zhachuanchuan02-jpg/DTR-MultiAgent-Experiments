"""Publish only the scope actually supported after the incident. Never signs MAIN or Stage 3."""
from recovery_package import *
def get(name):return read(OUT/(name+'.json'))
def n(i):return f'{i:,}'
def local(t):return dt(t).astimezone(datetime.timezone(datetime.timedelta(hours=8))).strftime('%Y 年 %m 月 %d 日 %H 时 %M 分 %S 秒')
def render():
    require_partial()
    rr=read(DR/'replay.json');finance=get('FinancePartial');meter=get('LastMeterObservation')
    cert=get('PositiveAuditPartial');neg=get('NegativeAuditPartial');extra=get('ExtendedFailureReview');exact=get('ExactFailureRecheck')
    st=get('RecoveredStatistics');res=get('ResourcePartial');ki=get('KnowledgePartial');pair=get('OutcomesPartial')
    val=get('ValidationPartial');stop=get('StopTest');arch=get('Preservation');coverage=get('IndexCoverage');scope=get('DesignVerified')
    guarded=get('BoundaryPartial');ct=get('ContentPartial');agg=get('TwoAggregatePaths');script=get('HistoricRecordProvenance')
    require(not any(t['gate'] for t in (rr,finance,meter,cert,neg,extra,exact,st,res,ki,pair,val,stop,guarded,ct,agg,script)),'closure not permitted')
    require(coverage['retained']==arch['historical_verified'] and arch['matched']==8129,'archives')
    require(rr['events']==finance['committed_seats']==stop['blocked_request_bodies']==22472 and rr['rounds']==5618,'coverage')
    require(agg['historic_delta']==meter['historic_delta']==finance['account_delta'] and not agg['counter_differences'],'aggregate check')
    require(cert['accepted']==cert['claims']==cert['strict_type_matches']==cert['declaration_hash_matches']==cert['kernel_equivalent']==rr['positive_candidates']==11679,'claims')
    require(not any(cert[k] for k in ('nonstandard_axioms','admit','sorry','clean_type_disagreements')),'positive discrepancy')
    require(cert['certified_sha']==fhash(DR/'certified.jsonl') and set(cert['axioms'])<={'propext','Classical.choice','Quot.sound'},'kernel')
    require(ki['primary']==st['primary']==pair['primary']==res['primary']==150 and ki['repeats']==pair['repeats']==15,'cohorts')
    require(pair['arm_pairs']==150 and pair['first_sha']==pair['second_sha'] and pair['draws']==20000 and pair['holm']==6,'paired methods')
    require(st['complete_repeats_with_resource_data']==13 and st['disagreements']==res['differences']==ki['disagreements']==pair['disagreements']==0,'disagreements')
    require(extra['journal']==fhash(DR/'extended_results.jsonl') and extra['covered_failed_actions']==4232 and exact['identical_diagnostics']==248,'negative scope')
    require(not any(t.get('unexpected_acceptances',0) for t in (neg,extra)),'inspect accepted failure')
    require(val['training_blocks']==150 and not val['heldout_reads'] and not val['heldout_calls'] and val['fresh_certificates'],'CV scope')
    require(fhash(EV/'runtime_modules.sha256')==read(EV/'runtime_inventory.json')['sha256'],'runtime')
    require(scope['complete_arms']=={'main':1500,'repeat':158} and scope['enrolled']==150,'blocks')
    require(read(OUT/'candidate_rebuilt/prior.json')['authorization']=='PENDING','policy authorization')
    require(not (EV/'settled.json').exists(),'unexpected gate')
    all_stats=st['scalar_comparisons']+ki['comparisons']
    methods=extra['methods'];classes=cert['counts'];tiers=res['main_suffix_only']
    first=tiers['full'];second=tiers['deploy'];acct=finance['account_delta']
    text_savings=1-second['total_tokens']/first['total_tokens']
    cut=read(EV/'transport_22491.json')
    require(cut['extra_successful_ids']==[22489,22490] and cut['ids']==list(range(22491,22497)) and len(cut['readings'])==8,'cancellation scope')
    require(len({r['used'] for r in cut['readings']})==1,'unknown earlier settlement')
    increment=D(read(OUT/'meter_after_worker.json')['used'])-D(cut['readings'][0]['used'])
    require(increment==D('4.9700'),'post-interruption delta')
    z=dict(scope='surviving records only',status='DISPATCH_STOPPED',gate=False,final=False,blind=True,stage3_authorized=False,stage3_calls=0,review_utc=utctime(),
        counts=dict(planned=22720,committed=22472,main=150,complete_repeats=15,planned_repeats=18,receipt_verified_new_seats=None),
        layer_1=dict(requests=rr['events'],off=rr['off_seats'],exact_content=ct['total_exact'],wire_payloads_all_available=False),
        layer_2=dict(archived_attempts=finance['historical']['attempts'],historic_valid=finance['historical']['valid'],increment_after_22390=str(increment),final_bill=False,project_observed_tokens=acct['total_tokens'],observed_balance=meter['balance'],as_of=meter['utc']),
        layer_3=dict(positive=cert['accepted'],full=classes['full'],lemmas=classes['lemma'],failed_stratified=neg['selected'],failed_exact_overlapping=extra['covered_failed_actions'],clean_lean=cert['lean']),
        layer_4=dict(historic_scalars=all_stats,resource_checks=res['checks'],available_repeats=15,partially_paired_checks=pair['comparisons'],complete_18=False),
        blockers=['original SQLite/writing logs unavailable','unbound responses at three first incomplete barriers','cannot certify receipt identity or final price allocation','planned 18 repetitions not complete'])
    put(OUT/'PartialReview.json',z)
    status=ROOT/'RECOVERY_STATUS.md';before=OUT/'status_before_lean.md'
    if not before.exists():
        require(fhash(status)=='6174a45f0e9581811fa7b906fb6a168a346cf749b0f63f526d727bc7d87f1f43','status edited')
        before.write_bytes(status.read_bytes())
    original=before.read_text();portion=original[original.index('## 当前能确认的进度'):original.index('## 保全与复核')]
    oldline=next(r for r in portion.splitlines() if r.startswith('|账面余额'))
    meternote='与停发后的首次读数相比，余额和用量均未再变化。' if meter['stable_cash'] and meter['stable_counts'] else '后续账面发生变化，尚无法把差额归给本实验。'
    portion=portion.replace(oldline,f"|账面余额|{local(meter['utc'])} 复查为 {D(meter['balance']):,.4f} 元。{meternote}|")
    portion=portion.replace('已完成的重复臂','已完成的重复实验臂').replace('合计 158 个完整实验臂','合计完成 158/180 个重复实验臂').replace('的界面数','的进度记录')
    portion=portion.replace('16 时 20 分的进度记录是 22,388。第一次检查 SQLite 已有 22,390 条成功回执。另六笔取消的在途请求经多次只读核对，没有增加成功数或 token。','16 时 20 分的进度记录停在 22,388。检查 SQLite 时，编号 22489、22490 的两份成功回执已经提交，实际为 22,390 席。[八次只读计量](evidence/transport_22491.json)证明另外六笔中断记录没有多计成功或 token。')
    portion=portion.replace('原平台计量只有汇总值','所用计费接口只提供汇总值')
    portion=portion.replace('每题按顺序推进，必须先恢复各自最早中断的轮次。','每题按顺序推进，必须先恢复各自最早中断的轮次。[三个轮次的 12 个席位](recovery_22482/BoundaryPartial.json)中，有 2 个请求正文与更早的席位重复，单凭正文指纹不能确认扣费归属。')
    portion=portion.replace('。该估计无法代替逐席回执。','。这比可逐席核对的完整轮次多 10 席，差额需要原始回执才能确认。')
    restore=original[original.index('## 解除阻塞所需材料'):]
    doc=f"""# DTR v3 主实验恢复与复核记录

**{local(z['review_utc'])}，北京时间。当前为临时停发，未达到揭榜条件。** 运行中的主账本、写前日志、原执行日志和两个断点目录在约 17 时 28 分至 17 时 32 分之间从原路径消失，原因未确定。发现后立即写入 [DISPATCH_STOPPED](DISPATCH_STOPPED)。原脚本在本地校验结束后报无法打开数据库，17 时 58 分退出。没有再次启动模型派发。

根目录两份阶段稿、`PROGRESS.md` 和原 `SHA256SUMS` 保留各自历史状态。未签发 `MAIN_STEP5_CLOSED`，未创建推理完成凭证，未将局部结果写成正式验收，也未读取留出题面或调用 Stage 3。下列范围可在[复核摘要](recovery_22482/PartialReview.json)中核对。

{portion}## 哪些结果已经核实

### 一　题目、快照和输入

320 道题均为预锁主池题。代数、数论、组合离散、函数分析的入组数依次为 37、38、38、37。代数前缀未解只有 37 道，按预定顺序由离散类补 1 道。[抽题与掩码](recovery_22482/DesignVerified.json)符合计划。六种半清席位对在 150 个主块中各 25 次，18 个重复块按原计划各 3 次。现有重复数据不能当作已达到这一配额。

[已保存的轮次](recovery_22482/audit/replay.json)覆盖 {n(rr['events'])} 个请求，逐条重建并核对请求指纹、冻结快照、角色、掩码和私有状态。关通信的 {n(rr['off_seats'])} 席没有后缀新增同伴卡。旧导出中的 22,312 次尝试全部匹配请求指纹。重建只使用主池声明与先前实验状态，没有调用本地参考证明。缺失的原始网络请求和响应无法逐条核验。

用各轮存下的字段还原分节、缩进和证明包装，再按事故前的 SHA-256 对[可恢复的正文](recovery_22482/ContentPartial.json)逐字检查。{n(ct['total_exact'])} 条匹配，其中 {n(ct['empty'])} 条正文为空。对其中另有旧导出的 {n(ct['old_export_visible_lengths_checked'])} 条，本地 cl100k 输入输出计数也一致。这些正文不含完整计费回执。

### 二　钱与 token

[历史逐笔复算](recovery_22482/FinancePartial.json)覆盖 22,214 条有效导出和 693 个结算窗口，逐席分摊与旧表相符。旧表有 98 次失败，其中 HTTP 429 有 8 次、503 有 71 次、403 有 8 次、无 HTTP 状态有 11 次。最后一次对齐至 22,471 席时，原账本累计记录 107 次失败。缺失区间不能补报全程重试率。

[期初直接相减](recovery_22482/TwoAggregatePaths.json)与从最近已对齐断点累加的八项计量结果一致。表内以事故后、原进程已经退出时的稳定读数为限。服务端输入由未缓存和命中缓存两部分组成，推理属于输出中的子项。

|账面项目|数值|
|---|---:|
|未缓存输入|{n(acct['input_tokens'])}|
|缓存命中|{n(acct['cache_read_tokens'])}|
|输出，含推理|{n(acct['output_tokens'])}|
|其中推理|{n(acct['reasoning_tokens'])}|
|总 token|{n(acct['total_tokens'])}|
|缺逐席导出的总 token|{n(finance['without_seat_exports'])}|
|账户相对期初增量|{finance['increment']} 元|
|期初结转|{finance['carry']} 元|
|扣除结转的主实验已观察增量|{finance['main_net_increment']} 元|
|相对 22,214 席时新增扣款|{finance['post_22214']} 元|
|相对本次 22,390 席对账点的新增扣款|{increment:.4f} 元|

旧断点后的用量无法精确拆到各席，本表不充当结算单。[最后一次只读复查](recovery_22482/LastMeterObservation.json)单独保留。

### 三　洁净 Lean 验证

[独立新进程](recovery_22482/PositiveAuditPartial.json)使用 Lean 4.33.1，重编现存完整轮次的 {n(classes['full'])} 份整题证明和 {n(classes['lemma'])} 份辅助引理，合计 {n(cert['accepted'])}/{n(cert['claims'])}。声明哈希、类型与内核定义等价全部通过。{cert['contextual_rechecks']} 份受局部上下文影响的证明另以独立目标复验，洁净类型差异为零。没有 sorry、admit 或超出 propext、Classical.choice、Quot.sound 的公理。每一批的负夹具也按预期拒绝。

原外部 mathlib 导入路径在运行中不可用。仅在本项目的 `runtime_mount` 内以本机缓存恢复同一版本。重新核对 320 个静态声明、14 项解析测试、6 正 14 负夹具，以及 34,760 个编译文件的[模块指纹](evidence/runtime_inventory.json)。未写入旧项目。

- 31,220 个失败动作中，6,056 个可以核对规范化动作。按 363 个可恢复分层抽取 [422 项](recovery_22482/NegativeAuditPartial.json)，无改判。3 项的初次报错位置不同，原因是私有笔记去掉首行两个空格。恢复完整原文后，[248 项逐字复验](recovery_22482/ExactFailureRecheck.json)的报错全部与当时一致。
- 对正文哈希吻合的回复，又覆盖[全部 {n(extra['covered_failed_actions'])} 个失败动作](recovery_22482/ExtendedFailureReview.json)，其中包含上面的 248 项。Lean 实际重验 {n(methods.get('lean',0))} 项，空提交 {n(methods.get('empty',0))} 项，安全筛查 {n(methods.get('filter',0))} 项，超时 {n(methods.get('timeout',0))} 项。没有意外通过，{n(extra['identical_diagnostics'])} 项报错完全一致。无法将此结果推及未恢复的正文。

### 四　统计、机制与部署成本

[两套统计代码](recovery_22482/RecoveredStatistics.json)对历史资料中可成对计算的 150 个主块和 13 个重复块复算。与[知识保留](recovery_22482/KnowledgePartial.json)合计 {n(all_stats)} 个统计量，另有[资源核对](recovery_22482/ResourcePartial.json) {n(res['checks'])} 项，差异为零。固定调用、每百万 token、每元、四档等 token 截断、首胜即停及策略族统计均使用原口径。费用来自同一套旧导出和结算窗口，策略族来自原轮次标签。不能据此宣称完整原始回执也已双路复核。

[另按最新的 15 个完整重复块](recovery_22482/OutcomesPartial.json)，逐题事件与洁净证明标签两条路径对照 {n(pair['comparisons'])} 项，差异为零。覆盖 150 个主块、150 对已完整重复的题臂、精确 McNemar 交并主检验、6 个通信交互、20,000 次题族 bootstrap 与 Holm 校正、保留席溢出、救回和丢失及组合分解。在 15 个完整重复块的 150 对题臂中，有 {pair['all_flips']} 对在首次与复跑之间改变了胜负，暂计 {pair['all_flips']/pair['arm_pairs']:.2%}。缺少的 3 块未填零，完整 18 块的翻转率仍待核定。中期继续保留分档结果。

下面合并主实验十档，排除前缀与重复，仅作部署成本核算。首胜即停按四席同步轮次结束计算，费用为旧窗口分摊值。

|方式|调用数|总 token|其中输出|已扣分摊，元|
|---|---:|---:|---:|---:|
|跑满三轮|{n(first['calls'])}|{n(first['total_tokens'])}|{n(first['completion_tokens'])}|{D(first['cash_cny']):.4f}|
|首个成功轮结束即停|{n(second['calls'])}|{n(second['total_tokens'])}|{n(second['completion_tokens'])}|{D(second['cash_cny']):.4f}|

同一批轨迹回放可少用 {n(first['calls']-second['calls'])} 次调用、{text_savings:.2%} 总 token。这是历史回放估算，没有另外花钱执行部署试验。

## 控制方案与证据保全

- [五折复核](recovery_22482/ValidationPartial.json)仅用 150 个首次主块。2,400 个折外得分、900 个决策、750 条可观察剂量记录及 156 条拟合方程通过检查。旧候选文件有 6 份按原哈希重现，80 个顺序位均为空，授权仍是 PENDING。既有[四组中期图](recovery_22482/InterimFiguresChecked.json)对应 13 个重复块，未更新为终榜。
- [临时拦截](recovery_22482/StopTest.json)覆盖 30 个动态入口。重建输入在三条派发路径共遭拒 67,416 次，无联网、凭证访问或数据库连接。单席脚本只做静态检查，没有运行。无法验证遗失数据库内部的关闸状态。
- [事故保全副本](work/receipt_recovery/intact_before_repair.zip)的 8,129 个成员与实际文件逐字一致。[旧索引](recovery_22482/IndexCoverage.json)共 8,143 项，原位置相同 {n(coverage['unchanged'])} 项，在隔离恢复区另找回 {n(coverage['recovered'])} 项，仍有 {coverage['changed_or_missing']} 项[缺失或已变化](recovery_22482/missing_index.csv)。恢复区只认原 SHA-256 完全吻合的旧文件。旧停发记录用已知字段和时间窗口重建，核对了[两处原摘要](recovery_22482/HistoricRecordProvenance.json)，只存历史副本。第一步 111 项及原探针 333 项的元数据均未变。
- [旧抽样清单](recovery_22482/HistoricalSampleBinding.json)使用原先的分层、时间范围和摘要复原，906 个历史抽样中有 120 个进入了本次逐字原文复验。原先的详细复验日志仍缺失。本次核验以各项新证据列出的范围为准。
- 本次[补充 SHA-256 索引](recovery_22482/SHA256SUMS)以 `main_step5/` 为工作目录核对。[独立恢复包](work/receipt_recovery/partial_recovery.zip)及其[校验值](work/receipt_recovery/partial_recovery.zip.sha256)供备份。包内不含遗失账本和完整的 mathlib 缓存。

{restore}"""
    known=OUT/'status_digest.txt'
    require(fhash(status)==fhash(before) or (known.exists() and known.read_text().strip()==fhash(status)),'do not overwrite external work')
    status.write_text(doc);known.write_text(fhash(status)+'\n')
    print('Scoped report',fhash(status),'No formal signoff issued')
if __name__=='__main__':render()
