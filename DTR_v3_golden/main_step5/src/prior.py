"""Offline, text-only preregistration. Creates a policy file, no client for the untouched questions."""
from common import *
from report import pct,md,num,ts,as_cny
from control import CTL,POLICIES,FEAT,ACTION,HALF,features,probabilities,decide,fold_id
def propose(interim=False):
    if interim:require(CTL==ROOT/'checkpoint_22214/control' and ANA==CTL.parent/'analysis' and read(ROOT/'DISPATCH_STOPPED')['temporary'],'checkpoint path')
    else:require((ROOT/'MAIN_STEP5_CLOSED').exists(),'main still open')
    v=read(CTL/'validation.json');fit=read(CTL/'policy.json');cost=read(ANA/'BillingAudit.json')['A']
    scores=v['policy'];t=read(ANA/'DualStatistics.json')['main'];n=t['n'];folds=v['folds']
    primary=selection()['selected']
    require(v['model']==fhash(CTL/'policy.json') and fit['script']==fhash(ROOT/'src/control.py') and fit['source']==sha(primary),'model drift')
    labels=['未交完整证明比例','长度截断比例','连续两轮同错','末轮与其他席同策略族','有已证且未共享引理','末轮无策略标签','连续两轮动作完全重复']
    params=fit['weights'];budget_data=csvrows(ANA/'arms.csv')
    def mean(k):
        x=[float(a['accrued_cny']) for a in budget_data if a['phase']==k]
        return sum(x)/len(x),sorted(x)[math.ceil(.9*len(x))-1]
    prefix=mean('prefix');suffix=mean('main')
    full_mean=80*prefix[0]+480*suffix[0];full_p90=80*prefix[1]+480*suffix[1]
    eligible=len(selection()['unsolved'])/320;normal=80*prefix[0]+eligible*480*suffix[0]
    traffic=read(ANA/'Traffic.json')
    elapsed=traffic['elapsed_s']
    if not interim:elapsed-=read(ANA/'RestorationAudit.json')['suspension_seconds']
    full_time=6400*elapsed/cost['counts']['successes']/3600
    allocation=[]
    for i in range(80):
        series=sorted(HALF,key=lambda pair:sha(['DTR-S3-pair-v1',i//6,list(pair)]))
        rnd=list(series[i%6])
        policies=sorted(POLICIES,key=lambda pol:sha(['DTR-S3-arms-v1',i//6,pol]))
        j=i%6
        allocation.append(dict(position=i+1,draw=rnd,order=policies[j:]+policies[:j]))
    # The following are blank ordinal positions. No data from the held-out set is consumed.
    draft=dict(version=1,authorization='PENDING',observed_heldout=0,learner=fhash(CTL/'policy.json'),method=fhash(CTL/'DECISIONS.md'),
       positions=allocation,unit='eligible question',condition='after two unsuccessful rounds',communication='on',prefix=8,arm_calls=12,
       choices=list(POLICIES),contrasts=[['Whom','Random2'],['When','Random2'],['Control','Random2']],alpha=.05,
       correction='Holm 3 one-sided exact matched McNemar tests',
       declared_max=6400,budget=dict(mean=full_mean,p90_sum=full_p90,v2=336,unit_hold=.105,warning=800,hard=900),
       counterfactual_reuse=False)
    put(CTL/'prior.json',draft,locked=True)
    # Verify frozen policy inputs and held-out fold assignment by second implementation.
    import math as m
    tests=0;per={r['p']:r for r in csvrows(CTL/'decisions.csv') if r['policy']=='When'}
    choices={(r['p'],r['policy']):r for r in csvrows(CTL/'decisions.csv')}
    pred={(r['p'],r['action']):r for r in csvrows(CTL/'predictions.csv')}
    table_in={(x['p'],int(x['seat'])):[float(x[k]) for k in FEAT] for x in csvrows(CTL/'features.csv')}
    for i,p in enumerate(primary):
        fold=int(per[p]['fold']);ff=folds[fold-1]
        require(fold==fold_id(n)[i]+1 and p in ff['validation'] and sum(p in x['validation'] for x in folds)==1,'split error')
        x=[table_in[p,j] for j in S];w=ff['weights'];by={}
        for action in ACTION:
            k=len(action);L=w[0]+(w[14+k] if k else 0.)
            for j in range(7):
                mu=sum(u[j] for u in x)/4
                difference=sum(x[r-1][j]-mu for r in action)/2
                L+=(w[j+1]+w[19+j]*k/4)*mu+w[8+j]*difference
            val=1/(1+m.exp(-L))
            code=''.join(map(str,action)) or '-'
            require(abs(float(pred[p,code]['prediction'])-val)<1e-12,'score replay')
            by[action]=val;tests+=1
        draw=tuple(selection()['allocation'][p]['half'])
        def ordered(score,options):return sorted(options,key=lambda a:(-round(score(a),14),len(a),a))[0]
        best=ordered(lambda a:by[a]-.005*len(a),ACTION)
        cb=best if by[best]-.005*len(best)>=by[()]+.03 else ()
        wb=draw if sum(by[a] for a in HALF)>=6*(by[()]+.03) else ()
        pred_actions=[(),tuple(S),draw,ordered(by.get,HALF),wb,cb]
        for j,policy in enumerate(POLICIES):
            name=''.join(map(str,pred_actions[j])) or '-'
            require(choices[p,policy]['choice']==name,'action replay '+p+' '+policy)
    from check_cv import check
    independent=check(interim=interim)
    put(CTL/'checked.json',dict(policies=6,position_checks=independent['positions'],score_checks=tests,mask_checks=n*6,repeats=0,heldout=0,differences=0,independent=independent))
    numbers=lambda v:f'{v:+.7f}'
    tag={'Keep':'全留','Reset4':'全清','Random2':'随机清两席','Whom':'Whom','When':'When','Control':'联合控制'}
    text=[]
    text.append(f"""# Stage 3 控制策略冻结稿

**待 Gate 审批，尚未启动。** 本稿只使用 Stage 2 首次主块的 {n} 道题。探针、重复块以及 80 道独立留出题均未进入训练或交叉验证。审批前不会对留出题发出任何请求。

## 一　验证对象

每题先用同一配置做两轮四席前缀。已通过的题记录成功，不再分叉。两轮后仍未通过的题全部入组，冻结私有状态和公板。固定开通信，三轮四席后缀。每个入组题实跑以下六个策略，即使两个策略恰好给出相同动作也单独发出请求。题内角色相同，各臂使用配对种子和独立状态。仅在前两轮都结束时作一次决定。

|策略|动作|
|---|---|
|全留|保留四席|
|全清|重置四席|
|随机清两席|按预先锁定的随机席对重置|
|Whom|必须清两席，选择预测成功率最高的一对|
|When|六种半清的平均预测成功率比全留高至少 3 个百分点时，立即重置预抽的两席，否则全程保留|
|联合控制|在全部 16 种重置集合中选择下述净得分最高者，超过全留至少 3 个百分点才执行|

这里的 When 只回答前缀结束时是否应当干预。主实验没有随机比较更早或更晚的切换时点。联合控制只优化这个单次决策，无法从这一设计推出跨轮动态最优性。

## 二　如何打分

席位 i 的输入向量为 xᵢ，七个特征依下表取值。前两项取两轮中事件出现的比例，其余项取 0 或 1。已证私有引理指任一前缀轮出现至少一条通过且没有共享的辅助引理。重复动作要求首轮有实际内容，且两轮的事实、论证与完整证明经空白规范化后相同。错误签名须非空。策略族取第一项可识别战术所属类别，规则冻结在 [stats_a.py](main_step5/src/stats_a.py)。

令 μ 为四席的特征平均。给定重置集合 A，令 k 为其大小，d 为 A 中所有席的 xᵢ 减 μ 后求和再除以 2。逻辑分数为

$$L(A)=b+b_k+u^T\\mu+v^Td+w^T\\mu\\,(k/4),\\qquad q(A)=1/(1+e^{{-L(A)}}).$$

截距 b = {numbers(params[0])}。k 从 0 到 4 的剂量偏置依次为 0、{'、'.join(numbers(x) for x in params[15:19])}。""")
    text.append(md('特征|均值系数 u|席间差系数 v|比例交互系数 w',[[label,*[numbers(params[j+i]) for j in (1,8,19)]] for i,label in enumerate(labels)]))
    text.append(f"""联合控制的净得分等于 q(A) 减 0.005k。若多种方案并列，先选少清的，再按席号字典序取第一种。Whom 按 q(A) 排序，同样按字典序破同分。表中系数仅为阅读取七位小数，实际计算使用 [policy.json](main_step5/control/policy.json) 的完整精度和 [control.py](main_step5/src/control.py)。训练按每题五种开通信剂量各一行，损失为二项负对数似然之和加 4 倍非截距系数平方和。

## 三　主池上的离线交叉验证

每 12 个相邻入组位为一个掩码随机化块。同块同折，五折训练和测试互斥。重复结果不参与拟合。共核对 {tests} 个折外行动得分与 {n*6} 个决策。五种可观察剂量共 {v['observations']} 条折外预测，Brier 均方误差 {v['validation_brier']:.4f}。独立复核从前缀回执重建 {independent['covariate_cells']} 个特征值，以洁净证书重算各策略估计，并核对五折与全样本拟合的 {independent['training_equations']} 条一阶条件，最大残差 {independent['max_score_residual']:.2g}。拟合办法、阈值和评分规则在主池后缀结果揭示前写入 [开发约束](main_step5/control/DECISIONS.md)。

每题每档只观察到一个实际掩码。全留、全清、随机半清和 When 都能逐题回放。Whom 和联合控制往往选到未实跑的组合，匹配率低时估计会很不稳定。匹配题中的成功数只描述这部分题。""")
    text.append(md('策略|匹配题数|匹配题通过|有效样本量|折外平均预测|逆概率估计|增广估计|触发题数|平均清空席数',
          [[tag[a],z['matched'],z['solved_on_matches'],f"{z['ess']:.1f}",pct(z['predicted']),pct(z['ips']),pct(z['dr']),z['triggered'],f"{z['mean_k']:.2f}"] for a in POLICIES for z in [scores[a]]]))
    text.append(f"""对于依赖具体席号的策略，命中指定掩码时的权重取组合数 C(4,k)，否则为 0。其余四个可回放策略取权重 1。逆概率估计对权重乘实际胜负取平均，增广估计对预测值加权重乘观测残差取平均。有效样本量为权重和的平方除以权重平方和。逆概率和增广估计均可能超出 0 到 1，保留原值。结果属于策略开发证据，不能当成 80 道留出题的实测结果。

## 四　事前检验与预算

将 Whom、When、联合控制分别与随机清两席做单侧配对精确 McNemar 检验，三项 Holm 校正，族错误率 0.05。全留和全清作为描述基线。每题按三轮后任一完整证明通过 Lean 计胜。主分母为全部未解入组题，同时报告以 80 题为分母、含前缀成功的端到端成功率。另报总 token、输出（含推理）、推理子项、每元解题和失败重试。执行时不调阈值、不改席对、不借主池题补足。

- 全覆盖上界为 80 × 8 加 80 × 6 × 12，共 6,400 条有效响应。按主池前缀均价 {prefix[0]:.4f} 元、主臂均价 {suffix[0]:.4f} 元，全量预计 {full_mean:.2f} 元。按本次未解比例 {pct(eligible)} 估算为 {normal:.2f} 元。
- 每一块都按本次单块 P90 计，前缀 {prefix[1]:.4f} 元、后缀 {suffix[1]:.4f} 元，合计 {full_p90:.2f} 元。按历史压力价 0.42 和 0.63 元计算为 336 元。P90 用于规划，个别题仍可能超过该值。
- 按每条 0.105 元的基础占款计算为 672 元，实际放行需按长输入、在途、未结和重试动态核算。建议审批停发线 800 元、硬限 900 元，账户保守可用 {as_cny(cost['allocation']['remaining'])} 元。主实验的停闸规则继续有效，本稿没有授权支出。
- 按本次三路实测吞吐折算，计入重试和本地恢复，扣除等待权限恢复的停发时段，若全员入组，推理约 {full_time:.1f} 小时，另加洁净重验。实际运行另建独立账本，仅在批准后启动。

[完整规则与预抽席对](main_step5/control/prior.json) 仅含 80 个顺序位置，按未解题原始顺序依次使用。每六个位置均衡六种席对，六个臂循环错序。未加载任何留出题。另见 [逐折估计](main_step5/control/validation.json)、[逐题决策](main_step5/control/decisions.csv) 和 [复算记录](main_step5/control/checked.json)。

模型 SHA-256 为 `{v['model']}`。控制计划 SHA-256 为 `{fhash(CTL/'prior.json')}`。""")
    page='\n\n'.join(text)+'\n'
    if interim:
        page=page.replace('# Stage 3 控制策略冻结稿','# Stage 3 控制策略候选稿（等待主实验复核完成）').replace('**待 Gate 审批，尚未启动。**','**暂不放行。** 主池 150 题已全量实跑并独立复核，重复块受 HTTP 403 影响，目前完成 13/18。阶段三尚未获得启动授权。')
        page=page.replace('(main_step5/control/','(control/').replace('(main_step5/src/','(../src/')
        page=page.replace('阶段三尚未获得启动授权。 本稿只使用 Stage 2 首次主块的 150 道题。','阶段三尚未获得启动授权。训练仅用 150 道题的首次主块。')
        (CTL.parent/'STAGE3_CANDIDATE.md').write_text(page)
    else:(V3/'STAGE3_PRIOR_PLAN.md').write_text(page)
    signal('frozen prior',fhash(CTL/'prior.json'))
if __name__=='__main__':propose()
