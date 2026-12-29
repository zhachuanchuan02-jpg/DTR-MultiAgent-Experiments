"""Appendix tables for the evidence about knowledge retention, generated offline."""
from common import *
from statistics import mean
import csv
A=ROOT/'analysis'
def get(s):return read(A/(s+'.json'))
def render(table,ratio):
    plan=read(ROOT/'data/gate15_plan.json')
    summary=get('summary'); signal=get('signal');claims=signal['paths'];test=get('private_tactics')
    quick=get('quick_recheck');replay=[get('rejudge_'+s) for s in ('prefix','suffix')]
    out=['## 5　引理在哪一步流失','',
     '“尝试”指同时提供 FACT 和 JUSTIFY。原题列只剔除忽略空格后与原命题逐字相同的提交。安全规则拦截包括使用本席不可见的名字。声明错误表示辅助命题本身未能通过 Lean 的声明检查。证明失败表示需要检查其证明体或相关依赖。各类按提交互斥计数，私有和公开均已通过内核。后三轮的私有和公开列按准许发布标志统计，关通信时不会投递新卡。','']
    fields='calls no_pair pairs identical safety statement proof private public'.split()
    table(out,['分组','回复','未成对','尝试','原题','安全拦截','声明错误','证明失败','私有','允许公开'],[[k]+[v[f] for f in fields] for k,v in claims.items()])
    a,b=claims['前缀未解'],claims['未解 R3']
    out += [f"未解题前缀有 {a['pairs']} 对命题与证明，{a['accepted']} 对通过。第 3 轮 16 席次有 {b['pairs']} 对尝试，{b['accepted']} 对通过。新规则允许 NONE，无法仅凭未提交识别动机。通过的第 3 轮命题中，首次产生旧板之外新命题组的数量为 {signal['frozen_first_observed_r3']}。",'',
            '[逐条分类](../analysis/lemma_path.csv) · [聚合结果](../analysis/signal.json) · [独立回放前缀](../analysis/rejudge_prefix.json) · [独立回放后缀](../analysis/rejudge_suffix.json)','',
            '### 5.1　对“非平凡”的追加敏感性检验','',
            '冻结时先按命题的数学作用标注是否平凡。后缀期间追加机械检查，不改变入组、半清席位、题序或已锁定的命题组。把所有前缀私有已核命题单独放入其原始上下文，禁用模型引理，逐个尝试与筛题相同的八种策略。随后去除所有原题假设，用纯 Lean 命令行重验能够一步解出的每个组合。','']
    table(out,['题号','别名','命题组','一步成立的策略'],[[v['id'],v['alias'],v['group'],', '.join(v['solves']) or '八种均未解出'] for v in test['results']])
    out += [f"共 {test['checks']} 次检查，单策略成功的 {len(quick['expected'])} 组中，{len(quick['axioms'])} 组在去掉原题假设后仍获验证。对未解快照，旧板之外候选命题组有 {signal['frozen']} 个，其中只有一个席位持有的有 {signal['sole_holder']} 个，排除八种一步可证后有 {signal['survive_tactics']} 个。有限策略未成功只表示这套检查没能解出。",'',
        '[逐项筛查](../analysis/private_tactics.json) · [独立简证](../lean_env/Gate15Simple.lean) · [简证核验](../analysis/quick_recheck.json)','',
        '### 5.2　恢复是否集中在一题','',
        '下表逐次拿掉一整题的六臂，检查总体恢复率对单题的敏感性。六臂来自同一冻结状态，不能当作六道独立题。','']
    arms=plan['arms']
    vv=[]
    for q in summary['participants']:
        z=signal['outcomes'][q];left=signal['leave_one_question_out'][q]
        vv.append([q]+[z[k] for k in arms]+[ratio(sum(z.values()),len(arms)),ratio(left['hits'],left['arms']),left['solved_questions']])
    table(out,['题号']+arms+['本题恢复','删本题后','剩余恢复题数'],vv)
    out+=['[逐题臂结果](../analysis/trial_metrics.csv) · [配对分解算术](../analysis/paired_outcomes.csv)','',
        '配对表的 Y 是团队至少一席过证。keep_delta 是半清后两位保留席相对全保留同席的成功数差。save 标记两端都失败且半清过证。combination_ref 把两个端点的席位结果按同一掩码组合成参照，供算术分解用。net 是半清真实结果减该参照。后端同输入有随机差异，各臂均独立实跑，这个参照不能替代真实关通信混合臂，也无法单独识别沟通效应。','']
    nc=get('no_splice')
    out+=[f"关通信半清臂与对应端点按清空席位逐个配对。第 4 轮请求哈希相同 {nc['request4']}/{nc['seats']}，规范化动作相同 {nc['same_action4']}/{nc['seats']}，三轮动作全同 {nc['same_trajectory']}/{nc['seats']}。实际席位成败有 {nc['mismatch_seats']}/{nc['seats']} 不同，团队成败有 {nc['mismatch_teams']}/{nc['teams']} 不同。动作比较基于 FACT、JUSTIFY 和 PROOF，候选组的提示和备注不计入动作签名。",'',
        '[逐席反查](../analysis/no_splice.csv) · [逐题反查](../analysis/no_splice.json) · [独立复算 VLR](../analysis/link_check.json)','']
    ss=get('seat_diagnostics')
    out+=['### 5.3　席位暴露与首解时点','',
        '半清保留数按题计，同题开关通信使用相同掩码。其余列按完整的席位和臂组合计，重复解出同题同臂不增加席位成功数。并列首解分别计入首解席位。','']
    table(out,['席位','半清保留题数','保留时过证','重置时过证','保留时首解','重置时首解'],
      [[k,v['kept_in_half'],ratio(v['kept']['wins'],v['kept']['n']),ratio(v['reset']['wins'],v['reset']['n']),v['kept']['first'],v['reset']['first']] for k,v in ss['by_seat'].items()])
    table(out,['通信','恢复臂','第 4 轮首解','收到新卡后首解','首解席均保留','首解席均重置','首解含第 2 席'],
        [[k,v['recovered'],v['round4'],v['first_after_peer_input'],v['first_all_kept'],v['first_all_reset'],v['seat2_at_first']] for k,v in ss['by_mode'].items()])
    out+=['第 4 轮两种通信条件均未收到新卡。收到新卡只表示存在使用机会。每题均用固定角色和一个半清掩码，故席位汇总同时受角色、题目与重置暴露影响。','',
        '[首解分支](../analysis/first_solution.csv) · [席位暴露](../analysis/seat_exposure.csv) · [首解汇总](../analysis/seat_diagnostics.json)','']
    out+=['## 6　复核记录','',
        '独立重判使用已记录的正文与原可见依赖，不向任何实验臂回传重判结果。提交数包括失败与安全规则拦截的核验请求，未提交的空栏与预先拦下的原题复述不在其中。每次模型回复可分别提交整题和辅助命题。','']
    table(out,['范围','核验请求','接受','判定变化','发布标志变化','命名依赖变化'],
        [[z['scope'],z['n'],z['accepted'],z['different_verdicts'],z['altered_publicity'],z['different_semantic_edges']] for z in replay])
    out+=['第一次后缀重判在关闭本地进程时发生模块命名冲突，未采用这次未完成的结果。将同名分析脚本改名为 knowledge_path.py 后，从头重判全部 24 条后缀并核对。该次修复未变更已锁定的模型输入、验证器、冻结记录或任何在线结果。','',
        '[首次离线退出日志](../logs/rejudge_suffix_initial.log) · [完整重判日志](../logs/rejudge_suffix.log) · [金额和用量复核](../analysis/receipts_audit.json)','']
    return out
