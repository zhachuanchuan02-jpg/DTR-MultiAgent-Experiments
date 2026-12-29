"""Publish paused-state records only. Final data release stays locked."""
from checkpoint_audit import *
from report import pct,md,num,as_cny
from archive import digest
from datetime import datetime as stamp
def safe_write(dest,body):
    note='<!-- DTR3 • checkpoint 22214 • not a gate -->\n'
    require(not dest.exists() or dest.read_text().startswith(note),'unrelated report present')
    dest.write_text(note+body.strip()+'\n')
def update():
    stop=check()
    a=read(OUT/'BillingAudit.json');b=read(OUT/'InputIsolation.json');u=read(OUT/'Resources.json');d=read(OUT/'DualStatistics.json')
    k=read(OUT/'MainStep5Audit.json');c=read(OUT/'Traffic.json');den=read(OUT/'NetworkDenial.json');precision=read(OUT/'PlotQA.json')
    new=read(V/'unscored_evidence.json')
    require(all(x['status']=='INTERIM' for x in (a,b,u,d,k,c)) and den['final']==False and stop['temporary'],'status')
    require(not (ROOT/'MAIN_STEP5_CLOSED').exists(),'stale checkpoint')
    require(d['differences']==a['cash_differences']==a['token_differences']==u['differences']==b['request_disagreements']==k['negative']['unexpected_success']==0,'unresolved')
    require(k['claims']==k['accepted']==11584 and k['declaration_hash_matches']==k['kernel_equivalent']==k['strict_type_matches']==11584,'kernel coverage')
    require(len(precision['plots'])==4 and all(not t['outside'] and not t['text_overlaps'] and not t['missing_glyphs'] for t in precision['plots']),'unreviewed chart')
    t=d['main'];dd=t['distribution'];n=t['n'];neg=k['negative']
    require(n==150 and t['repeat_n']==13 and dd[0]==54 and dd[-1]==19,'scope')
    ctl=BASE/'control';model=read(ctl/'checked.json');plan=read(ctl/'prior.json')
    require(model['differences']==0 and not model['heldout'] and plan['authorization']=='PENDING','no holdout work')
    scope='main_step5/checkpoint_22214/'
    def ref(f,label):return f'[{label}]({scope}analysis/{f})'
    data=csvrows(OUT/'all_arms.csv')
    pre=[t for t in data if t['phase']=='prefix'];core=[t for t in data if t['phase']=='main'];extra=[t for t in data if t['phase']=='repeat']
    def stats(tag,group):
        def total(f):return sum(D(x[f]) for x in group)
        return [tag]+[f'{int(total(f)):,}' for f in ('received','uncached','cached','completion_tokens','reasoning_tokens','total_tokens')]+[as_cny(total(f)) for f in ('posted_cny','with_estimate_cny')]
    costs=md('范围|有效响应|未命中输入|缓存输入|输出含推理|其中推理|总 token|实扣分摊（元）|含待结估算（元）',
       [stats(h,z) for h,z in [('两轮前缀',pre),('首次十档',core),('重复已收',extra),('总计',data)]])
    rows0=csvrows(OUT/'arms.csv');x1=[x for x in rows0 if x['phase']=='main']
    def total_main(f):return sum(D(x[f]) for x in x1)
    def budget(kind):
        z=sorted(D(t['accrued_cny']) for t in rows0 if t['phase']==kind);return as_cny(sum(z)/len(z)),as_cny(z[math.ceil(.9*len(z))-1])
    table0=md('领域|候选|前缀已过|前缀未过|入组|十档全败|部分成功|十档全胜',
        [[DOMAIN[h],v['n'],v['n']-v['eligible'],v['eligible'],v['selected'],v['dead'],v['selected']-v['dead']-v['full'],v['full']] for h in DOMAIN for v in [t['domain'][h]]]+[['总计',320,113,207,150,54,77,19]])
    saved_t=pct(float(1-total_main('deploy_total_tokens')/total_main('total_tokens')),2)
    saved_m=pct(float(1-total_main('deploy_accrued_cny')/total_main('accrued_cny')),2)
    cash=a['A']['cash'];alloc=a['A']['allocation'];gf=a['A']['guard'];prep=read(EV/'offline_tests.json')
    end=dt(a['supplement']['last']).astimezone(datetime.timezone(datetime.timedelta(hours=8))).strftime('%Y 年 %m 月 %d 日 %H:%M')
    supplement=a['supplement']['post_stop_increment']
    body=f"""# DTR v3 主实验阶段报告

**150 道入组题的 1,500 个主实验臂均已跑满。重复块完成 13/18，等待 StepThesis 恢复推理权限。** 目前状态为 `DISPATCH_STOPPED`。尚缺 506 条有效回答，未签发 `MAIN_STEP5_CLOSED`。本报告不提前公布各剂量排名或推断结论。

截至北京时间 {end} 的独立计费复核，累计 22,214/22,720 条有效回答，57,699,492 个 token。归属本次的已扣款为 **{as_cny(cash['billed'])} 元**，账面余额 **{as_cny(cash['balance'])} 元**。费用接口可用，推理端 8 次返回 HTTP 403。具体限制须由平台核实，原因未被计费接口证实。未使用其他凭证或模型。

## 实际跑到了哪里

320 题均完成两轮四席前缀，207 题未解。按事前名单取 150 题，保留 57 题未入组。每题在同一冻结状态上分出开、关通信各五档。每档分别重置 0 至 4 席，全部实跑三轮，每轮四席，不在首胜后停采。开通信可以在后两轮读取本臂最新同伴卡，关通信仍能读到两轮前缀的公板。

{table0}

150 题中至少一档成功 96 题，十档全败占 36.0%。组合与离散题有 19/38 道全败。这里的全败表示在本次给定的模型和额度中没有通过整题核验。候选按前缀结果筛选，不能把后缀成功率直接外推至原题库。

计划在首笔推理前锁定。角色按领域在 320 道候选中均衡轮换，同题各臂及重复保持不变。六种半清席对在 150 个主块中各出现 25 次，预抽 18 个重复块中各安排 3 次。还没有完整观测全部预抽重复，不能将计划中的均衡性当成已实现的重复分布。

## 还差什么

重复部分已收 1,654/2,160 条，136 个臂已完成。13 个十臂整块合计 1,560 条。其余 94 条均已计费，单列在完整配对之外。M147、M151、M153、M217、M293 分别还差 100、69、97、120、120 条。其中 6 个不同席位遇到 403，另有 500 席尚未发送。没有把缺席计作失败，也没有复用已成功的回答。

停发后核实同一原始请求的拒绝没有产生额外成功次数或用量。最后一次只补了一个原缺席，仍被拒绝。推理端没有给出恢复时间。账户持有人需要在 StepThesis 核实原科研推理权限及有效期，无需分享密钥。可直接查看 [服务暂停记录]({scope}PROVIDER_PAUSE.md)、{ref('missing.csv','逐臂缺口')} 和 {ref('missing_seats.csv','逐席恢复清单')}。

## 逐笔用量与预算

{costs}

输出已经包含推理，故总量等于未命中输入、缓存输入与输出之和。每条有效回答都保留供应端用量、本地 cl100k_base 可见输入和输出、耗时与分摊金额。有效回答的本地可见输入为 26,966,297，可见输出为 15,372,108。未返回用量的失败尝试将供应端字段留空，保留本地可见输入和错误记录。无候选的五次响应经独立计费核对，五项增量均为零，未当作有效回答。

暂停后又有 {as_cny(supplement)} 元延迟入账，已计入本表。成功次数及五项用量均无新增，原账本未改动。见 [补充读数]({scope}audit/delayed_settlement.json)。首次成功及用量增量前，计费接口先增加 {as_cny(cash['carry'])} 元，单列为前期延迟入账。含该笔在内的预算高水位增量为 {as_cny(cash['all_increment'])} 元。主实验按累计实扣分为 {alloc['windows']} 个窗口，按回执结束顺序，将累计权重与累计扣款匹配。未命中输入、缓存输入和输出每百万 token 使用历史权重 7.026377、0.724626、18.896265。两种计费边界估计在 {alloc['ambiguous_cuts']} 个窗口有差异。单席金额属于分摊值，平台没有逐席收据。估算尾部 {alloc['tail_calls']} 条约 {as_cny(alloc['tail_cny'])} 元。按尾部估计与用量差额取高预留后，保守可用 {as_cny(alloc['remaining'])} 元。

前缀八条的均价和 P90 分别为 {budget('prefix')[0]} 元及 {budget('prefix')[1]} 元。主块后缀十二条的均价和 P90 分别为 {budget('main')[0]} 元及 {budget('main')[1]} 元。最大瞬时预算占用为 {gf['maximum_exposure']:.4f} 元，远低于 2,000 元停发线。剩余 506 条按每条 0.105 元计算，基础占款为 53.13 元。原有长输入、重试和在途保护及 2,200 元硬限仍然有效。

### 跑满与首胜即停

首次主块 1,500 臂跑满时消耗 {int(total_main('total_tokens')):,} token、{as_cny(total_main('accrued_cny'))} 元。按首胜轮末停止的部署回放，需要 {int(total_main('deploy_calls')):,} 条回答、{int(total_main('deploy_total_tokens')):,} token、{as_cny(total_main('deploy_accrued_cny'))} 元。预计节省 {saved_t} 的 token 和 {saved_m} 的费用。四席同步发出，胜出当轮仍计全部四席。上述比较仅含后缀，费用节省是回放估计。

## 四层复核的实际范围

1. **输入与隔离。** 解析器先通过 {prep['parser_cases']} 个单测及 Lean 的 {len(prep['positives'])} 个正例、{len(prep['negatives'])} 个负例。独立重建全部 {b['wire_checks']:,} 次请求，包括未收齐四席的 3 轮。320 个前缀快照均匹配，关通信 {b['off_checked']:,} 条输入未发现新增同伴卡，未发现跨臂串用。题面只来自 Stage 2。参考证明未读入，探针和留出调用各 0 次。旧封存按文件标识、大小和时间戳等元数据核验，第一步 111 个文件和探针 333 个文件无变化。见 {ref('InputIsolation.json','输入与隔离记录')}。
2. **账本与执行。** 5,641 批实际派发均有前后计费读数，共 22,312 次尝试。其中 HTTP 503 有 71 次、429 有 8 次、403 有 8 次，另有 6 次连接故障和 5 次无法提取首项。供应端累计成功增量 22,219 次，包括上述 5 次零用量返回。服务端失败增量 84 次，另有 9 次尝试未计入服务端调用计数。SQLite、费用镜像、回执用量及独立整数权重分摊相互吻合。三路峰值 12 席在途，达到连续限流条件时降至两路。已完成 {c['rounds']:,} 个四席轮次，中位用时 {c['round_total']['median']:.2f} 秒，P90 为 {c['round_total']['p90']:.2f} 秒。首次主块从发出首笔至最后回执约 {c['phase']['main']['elapsed']/3600:.2f} 小时。见 {ref('BillingAudit.json','对账')} 和 {ref('Traffic.json','并发记录')}。
3. **独立 Lean 4.33.1 重验。** 完成四席快照的 {k['counts']['full']:,} 份整题证明与 {k['counts']['lemma']:,} 份辅助引理均通过，声明哈希及内核定义等价匹配 {k['accepted']:,}/{k['claims']:,}。无 sorry、admit 或额外公理。允许的三项为 propext、Classical.choice、Quot.sound。另有 6 条不成轮的回答单独复查，证成的 {new['checks']} 份引理未计分。失败提交分成 {neg['strata']} 层，共抽查 {neg['sampled']} 条。{neg['methods']['fresh-lean']} 条在新 Lean 进程中编译，另 {neg['sampled']-neg['methods']['fresh-lean']} 条复核空提交、禁用语法或同题引理。原始诊断一致 {neg['same_error']} 条，意外通过 0 条。{neg['recheck_timeout']} 条重验再次达到 900 秒上限。超时只表示限时内没有取得核验结果。见 {ref('MainStep5Audit.json','声明与失败抽样')}。
4. **双路复算。** 320 个前缀、150 个首块、13 个完整重复块合计 22,120 条有效响应进入配对汇总。两条路径分别从事件和原始回执加独立内核证书起算，核对 {d['scalar_comparisons']:,} 个统计标量和 {u['comparisons']:,} 项资源值，差异均为零。覆盖固定十二次响应、按总 token、输出、输出与推理两字段字面相加、每元效率和四档等量回放。等量回放的 50%、75%、100%、125% 以 on0 实耗中位数为基准，只纳入完整四席轮次。另核对预定单侧精确 McNemar 交并检验、6 项通信交互、20,000 次题族重抽与 Holm 校正、溢出、救回、丢失、组合分解、知识依赖和策略多样性。13 题的翻转与敏感性数字仅作内部核验，不能代替全 18 题。

## 运行中处理过的例外

- M043 的同席历史逐字复述过原命题。补充检查把额外声明绑定到同席上一轮回执，目标声明和模型参数不变。
- M118 与 M099 的 5 份整题证明受 Lean 自动生成的元组匹配器影响，带前置引理时的原始类型哈希不同。分别重编原上下文和原声明下的局部引理形式，核对声明文本、封存类型和内核定义等价。两路均过才记一次。见 [独立指纹复核]({scope}audit/declaration_checks.json)。
- M062 触发了原 140 秒本地读取期限。延长至 900 秒，保留原心跳上限。M147 和 M042 的部分枚举仍达到时限。辅助引理与整题分别核验，未把辅助引理超时直接计成整题失败。

## 断点与后续

临时停发验证覆盖 {len(den['blocked'])} 个入口，{den['attempts']:,} 条请求各测试三条发送路径，共 {den['dispatch_tests']:,} 次，联网及凭证读取均为 0。原权限恢复后须补齐 506 条、重新核对全部数据并通过正式关闸。阶段三只做了主池上的离线拟合，未取得付费授权。见 [停发标识](main_step5/DISPATCH_STOPPED)、{ref('NetworkDenial.json','断网测试')} 与 [Stage 3 候选规则](STAGE3_PRIOR_PLAN.md)。

[事前协议](main_step5/PROTOCOL.md) · [计划](main_step5/data/plan.json) · [入组与掩码](main_step5/data/selection.json) · {ref('calls.csv','逐笔记录')} · {ref('all_arms.csv','各臂用量与缺口')} · {ref('all_questions.csv','逐题用量')} · {ref('retries.csv','失败尝试')} · [核验索引](main_step5/README.md) · [SHA-256](main_step5/SHA256SUMS)

计划 SHA-256 为 `{stop['plan']}`。入组名单 SHA-256 为 `{stop['schedule']}`。
"""
    safe_write(V3/'MAIN_STEP5_REPORT.md',body)
    draft=(BASE/'STAGE3_CANDIDATE.md').read_text()
    draft=draft.replace('(control/','(main_step5/checkpoint_22214/control/').replace('(../src/','(main_step5/src/')
    i=draft.index('| 策略 | 匹配题数')
    j=draft.index('## 四',i)
    draft=draft[:i]+'完整交叉验证和分折决策已在本地留档，待 18 个重复块全齐后与主报告一并审阅。当前不披露各档结果。\n\n'+draft[j:]
    draft=draft.replace('账户保守可用','复核时账户保守可用')
    safe_write(V3/'STAGE3_PRIOR_PLAN.md',draft)
    for fname in ('MainStep5Audit.json','DualStatistics.json','Resources.json','InputIsolation.json','BillingAudit.json','Traffic.json'):
        copyfile(OUT/fname,ANA/fname)
    for name in ('calls.csv','all_questions.csv','all_arms.csv','missing.csv','missing_seats.csv','retries.csv'):
        copyfile(OUT/name,ANA/name)
    for f in (BASE/'figures').iterdir():
        if f.suffix in ('.pdf','.png'):copyfile(f,FIG/('interim_'+f.name))
    safe_write(ROOT/'README.md',f"""# DTR v3 运行断点

**因 StepThesis 拒绝推理暂停，尚未关闸。** 已完成 150 题主块，18 个完整重复块中完成 13 个。原始账本与本地核验目录保留，未生成最终放行标记。

- [阶段报告](../MAIN_STEP5_REPORT.md)、[进度](PROGRESS.md)、[权限与待补记录](checkpoint_22214/PROVIDER_PAUSE.md)、[控制候选稿](../STAGE3_PRIOR_PLAN.md)。
- [事前协议](PROTOCOL.md)、[锁定计划](data/plan.json)、[主块及重复顺序](data/selection.json)。
- [逐笔](analysis/calls.csv)、[逐臂](analysis/all_arms.csv)、[逐题](analysis/all_questions.csv)、[逐臂缺口](analysis/missing.csv)、[逐席恢复清单](analysis/missing_seats.csv)。账本的 id 对应逐笔表，p、arm、r、seat 指定唯一席位。充值和推理权限需分开核实。
- [输入复核](analysis/InputIsolation.json)、[账单复核](analysis/BillingAudit.json)、[内核复核](analysis/MainStep5Audit.json)、[双路统计](analysis/DualStatistics.json)、[临时停发拦截](checkpoint_22214/analysis/NetworkDenial.json)。

checkpoint_22214 是独立保存的中期审计。analysis 中的 all_arms 和 all_questions 包含所有实际开销，缺席不会补零当作结果。checkpoint_22214/analysis 中的 arms、rounds、questions 仅纳入 320 个前缀、150 个主块和 13 个完整重复块。实际原始回执有 94 条额外用量。初次主块与前缀的洁净进程记录在 audit/kernel，重复部分和补充证书在 checkpoint_22214/audit/kernel。其余中期统计与四组带标记的内部图仅供核对，最终评审保留到重复块全部完成。

核对文件可在本目录执行 `shasum -a 256 -c SHA256SUMS`。索引包括本阶段报告、锁定输入、付款与校验代码、实际计费和回执、全部轮次及中期证书。排除临时目录、缓存、锁、零字节 WAL、SQLite 临时共享内存、索引本身和历史库。主账本单文件已通过独立完整性检查。后续若恢复授权，应保留暂停时的原始证据版本。
""")
    old=(ROOT/'PROGRESS.md').read_text().split('## 停发后的离线复核')[0].strip()
    old=old.replace('独立审计继续，所有配对指标以完整题块为准。','中期独立审计已完成，所有配对指标以完整题块为准。')
    old=re.sub(r'截至 [0-9 年月日:]+账户扣款高水位增加','账户扣款高水位增加',old)
    old=re.sub(r'账户扣款高水位增加 [^。]+。',f"截至 {end} 账户扣款高水位增加 {cash['all_increment']} 元，主实验可归属已扣 {cash['billed']} 元，另有 {cash['carry']} 元为前期延迟入账。",old)
    old=re.sub(r'账面余额 [0-9,.]+ 元。',f"账面余额 {as_cny(cash['balance'])} 元。",old)
    note=BASE/'PROVIDER_PAUSE.md'
    text=note.read_text().split('## 补充对账')[0].rstrip()
    note.write_text(text+f"\n\n## 补充对账\n\n北京时间 {end} 的只读计费复核显示，停发后补记 {as_cny(supplement)} 元，服务端用量与成功数没有变化。累计已用 {as_cny(cash['peak'])} 元，现有账面余额 {as_cny(cash['balance'])} 元。详见 [追加读数](audit/delayed_settlement.json)。\n")
    (ROOT/'PROGRESS.md').write_text(old+f"""

## 停发后的离线复核

截至北京时间 {stamp.now().strftime('%Y-%m-%d %H:%M')}，已复核 22,312 次请求、11,584 份已成轮正例及 906 条失败样本。6 条未收齐同伴的回答另行封存。150 个主块和 13 个完整重复块的两路统计均无差异。仍缺 506 条有效响应。未审定全部重复，也未放行后续阶段。详见 [阶段报告](../MAIN_STEP5_REPORT.md)。
""")
if __name__=='__main__':update()
