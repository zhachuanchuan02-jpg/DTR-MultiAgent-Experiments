"""Write the Chinese main report after the four independent checks and physical close."""
from common import *
def pct(x,d=1):
    if x is None:return '—'
    return f'{100*x:.{d}f}%'
def frac(x,n):return str(x)+'/'+str(n)+'（'+pct(ratio(x,n))+'）'
def pp(x):return '—' if x is None else f'{100*x:+.2f}'
def prob(x):return f'{x:.5g}'
def mil(x):return f'{int(x)/1e6:.4f}'
def yuan(x):return f'{D(x)/10**10:.4f}'
def num(x):return f'{x:,}'
def hours(s):return f'{s/3600:.2f}'
def ts(t):return dt(t).astimezone(datetime.timezone(datetime.timedelta(hours=8))).strftime('%Y-%m-%d %H:%M:%S')
def md(names,vals):
    names=names.split('|')
    def line(xs):
        items=list(xs);require(len(items)==len(names),'table length '+str(names))
        return '| '+' | '.join(str(x) for x in items)+' |'
    return '\n'.join([line(names),line(['---']+['---:']*(len(names)-1))]+[line(x) for x in vals])
def best(vals):
    v=max(vals.values());return '、'.join(k for k in vals if vals[k]==v)
def as_cny(x):return f'{D(x):,.4f}'
def c(a):return ('开' if a.startswith('on') else '关')+a[-1]
def report():
    close=read(ROOT/'MAIN_STEP5_CLOSED');deny=read(ANA/'NetworkDenial.json')
    require(close['status']=='MAIN_STEP5_CLOSED' and deny['network_calls']==0 and deny['credential_access']==0,'open')
    obj=read(ANA/'DualStatistics.json');t=obj['main'];v=obj['knowledge'];sel=selection();bill=read(ANA/'BillingAudit.json')['A']
    safety=read(ANA/'InputIsolation.json');kernel=read(ANA/'MainStep5Audit.json');traffic=read(ANA/'Traffic.json')
    prep=read(EV/'offline_tests.json')
    restored=read(ANA/'RestorationAudit.json');finalcheck=read(ANA/'CloseoutCheck.json')
    require(restored['status']==finalcheck['status']=='PASS' and finalcheck['all_after_stop'],'final reconstruction required')
    resume_delta=D(restored['previous_balance'])-D(bill['cash']['balance'])
    active=traffic['elapsed_s']-restored['suspension_seconds']
    cancel=restored['interruption']
    n=t['n'];rep=t['repeat_n'];uns=len(sel['unsolved']);hist=t['distribution'];deaths=hist[0];easy=hist[-1];mixed=n-deaths-easy
    counts=bill['counts'];tok=counts['token_totals'];cash=bill['cash'];alloc=bill['allocation'];guard=bill['guard']
    code=counts['http'];pri=t['primary'];gg=t['gamma']
    curves=lambda a,mode='full':t['curves']['main/'+a+'/'+mode]
    w={a:curves(a)['solved'] for a in ARMS}
    headline='半清同时优于两端，通过事前主检验' if pri<=.05 else '没有足够证据认定半清同时优于两个端点'
    gg_n=sum(q['holm']<=.05 for q in gg.values())
    f_count=sum(z['flip'] for z in t['flip'].values())
    full=sum(curves(a)['total_tokens'] for a in ARMS);deploy=sum(curves(a,'deploy')['total_tokens'] for a in ARMS)
    mean=lambda a:curves(a)['accrued_units']/1e10/n
    bytotal={a:curves(a)['per_million_total'] for a in ARMS}
    bycash={a:curves(a)['per_yuan'] for a in ARMS}
    byout={a:curves(a)['per_million_output'] for a in ARMS}
    fullmoney=sum(curves(a)['accrued_units'] for a in ARMS)
    stopmoney=sum(curves(a,'deploy')['accrued_units'] for a in ARMS)
    firstsuccesses=sum(x['first'] for x in t['flip'].values());repeatwins=sum(x['second'] for x in t['flip'].values())
    up=sum(x['up'] for x in t['flip'].values());down=sum(x['down'] for x in t['flip'].values())
    require(rep==18 and n==150 and firstsuccesses+up-down==repeatwins and up+down==f_count,'paired stability')
    doc=[];add=doc.append
    add(f"""# DTR v3 主实验报告

**{headline}。** 开通信时，全保留通过 {w['on0']} 题，清两席通过 {w['on2']} 题，全清通过 {w['on4']} 题。三档均来自相同的 {n} 道前缀未解题，主检验 p = {prob(pri)}。

- 两轮前缀筛过 320 题，{320-uns} 题已解，{uns} 题未解，按预先顺序入组 {n} 题。十档全败 {frac(deaths,n)}，至少一档通过 {frac(n-deaths,n)}，其中十档全胜 {frac(easy,n)}。另有 {mixed} 题在不同档之间分出胜负。
- 每档固定 12 条有效响应时，观察成功数最多的是 {best(w)}，共 {max(w.values())} 题。按每百万总 token 计，最高为 {best(bytotal)}，按每百万输出（含推理）计，最高为 {best(byout)}，每元效率最高为 {best(bycash)}。这些排名用于描述，只有事先指定的两项配对比较进入主检验。
- 主块十档一共消耗 {mil(full)} 百万 token。按四席同步、首次过证轮结束就停的方式回放，可节省 {pct(1-deploy/full)} 的总 token，后缀费用从 {yuan(fullmoney)} 元降至 {yuan(stopmoney)} 元。{rep} 题重跑的 {rep*10} 次配对中，{f_count} 次出现胜负翻转。
- 本次有 {num(counts['successes'])} 条有效响应，合计 {num(tok[-1])} token。账户高水位增加 {as_cny(cash['all_increment'])} 元，其中本次可归属已扣 {as_cny(cash['billed'])} 元，待结估算 {as_cny(alloc['tail_cny'])} 元。结算读数对应的账面余额为 {as_cny(cash['balance'])} 元。
- 四层复核均通过，推理入口已关闸。探针和 Stage 3 均为 0 次请求。[Stage 3 控制方案](STAGE3_PRIOR_PLAN.md)只做了离线拟合，等待单独授权。

## 1　题目如何入组

模型为 step-5，低推理档，最大输出 4096，温度 0.2。每题四席，第一轮各自尝试，第二轮可读同伴思路，之后冻结私有状态及公开信息。开通信的后缀在第 2、3 轮能看到同臂上轮新增的三张同伴卡。关通信仍能看冻结公板。清空 k 席仅清对应私有状态。所有档从各自独立的冻结副本起跑，后缀每档均实跑三轮，先通过也继续采样。

按预锁顺序，优先配额为 38、38、37、37，缺额按全局顺序补足。主分析的统计单位是一道独立题。前缀已经成功的题没有后缀，以下后缀成功率只适用于筛选后的样本。""")
    add(md('领域|候选|已过前缀|前缀未解|入组|十档全败|部分通过|十档全胜',
          [[DOMAIN[k],x['n'],x['n']-x['eligible'],x['eligible'],x['selected'],x['dead'],x['selected']-x['dead']-x['full'],x['full']] for k,x in ((g,t['domain'][g]) for g in DOMAIN)] +
          [['合计',320,320-uns,uns,n,deaths,mixed,easy]]))
    main_pairs='、'.join(str(k)[0]+' 和 '+str(k)[1]+' 号席 '+str(j)+' 题' for k,j in safety['main_pairs'].items())
    add(f"""每题的角色、席位排列和嵌套掩码在十档和重复块中保持一致。角色按领域在候选池中均衡置换。主块半清配对分别为 {main_pairs}。重复块每种席对 {min(safety['repeat_pairs'].values())} 次。每题的十档执行顺序事前打乱，重复使用另一组随机种子。完整配对和顺序见 [selection.json](main_step5/data/selection.json)。

## 2　每档都给十二次响应

on 表示开通信，off 表示关通信，末位数字为清空席数。团队任一席的完整证明通过 Lean 即记 1，辅助引理不计整题成功。表中每个百分比都以 {n} 为分母，同题可在多档通过。""")
    add(md('清空席数|开通信通过|开通信成功率|关通信通过|关通信成功率|开减关（百分点）',
           [[k,w['on'+k],pct(w['on'+k]/n,2),w['off'+k],pct(w['off'+k]/n,2),pp((w['on'+k]-w['off'+k])/n)] for k in '01234']))
    add('![十档剂量与题目难度分布](main_step5/figures/01_dose.png)')
    add('### 事先指定的配对主检验\n\n每一行都在相同题目上比较。只看两档胜负不同的题，在两者胜率相同的假设下，计算偏向清两席这边的精确二项右尾概率。')
    add(md('配对|仅清两席胜|仅对照胜|同结果|差值（百分点）|单侧精确 p|双侧 p',
         [[f'on2 对 on{j}',x[0],x[1],x[2],pp((x[0]-x[1])/n),prob(x[3]),prob(x[4])] for j,x in t['exact'].items()]))
    add(f"""主检验要求两个方向同时成立，取两项单侧 p 的较大值 {prob(pri)}，阈值 0.05。{headline}。其余剂量的高低不能替换事前对照。""")
    add("""### 通信会改变重置带来的增幅吗

对每个内点 k 和端点 j，先在同一题上算开通信时从 j 换到 k 的成败变化，再减去关通信时同样的变化。正数表示开通信下的相对增幅更大。区间按整题联合抽样 20,000 次取得，交互检验采用中心化双侧尾和加一校正，六项一起做 Holm 校正。""")
    interval=lambda z:f"[{pp(z['lo'])}, {pp(z['hi'])}]"
    add(md('清 k 与清 j|交互 Γ（百分点）|95% 区间|原始 p|Holm p|同题先平均后的 Γ',
            [[k[0]+' 与 '+k[1],pp(z['estimate']),interval(z),prob(z['p']),prob(z['holm']),pp(t['gamma_avg'][k]['estimate'])] for k,z in gg.items()]))
    add(f"共有 {gg_n} 项校正后 p 不超过 0.05。区间为逐项百分位区间。重抽以题为单位，保留十档间配对。随机数生成器 PCG64，种子 20261215。")
    add("""## 3　按实际资源比较

供应端输出 completion 已含 reasoning。主表用输出总数表示可见输出与推理的去重总量。为了便于复算，也列出直接将两个返回字段相加的口径，它会重复计算推理。每元解题数以本次账单分摊加待结估算为分母。全表只计初次主块的后缀。""")
    add(md('档位|解出|总 token（百万）|输出（百万）|其中推理（百万）|每百万总量解题|每百万输出解题|每百万字段相加解题|每元解题',
        [[a,w[a],mil(vv['total_tokens']),mil(vv['completion_tokens']),mil(vv['reasoning_tokens']),*[f'{vv[l]:.3f}' for l in ('per_million_total','per_million_output','per_million_literal','per_yuan')]] for a in ARMS for vv in [curves(a)]]))
    add(f"""### 每题给相同的实际 token 上限

on0 主块每题实耗中位数为 {t['median_times_2']/2:,.1f}。取其 50%、75%、100%、125% 向下取整。按先后顺序纳入整轮，下一轮将超限就停止。连第一轮都超限的题也保留在分母。该结果用已发生的回执回放，在线时无法提前知道完整一轮会花多少 token。""")
    caps=[50,75,100,125]
    add(md('档位|'+'|'.join([f"{z}%（{num(t['cuts']['on0/'+str(z)]['cap'])}）" for z in caps]),
        [[a]+[pct(t['cuts'][a+'/'+str(z)]['solved']/n,2) for z in caps] for a in ARMS]))
    leaders=[]
    for z in caps:
        scores={a:t['cuts'][a+'/'+str(z)]['solved'] for a in ARMS}
        leaders.append(f"{z}% 上限下 {best(scores)} 通过 {max(scores.values())} 题")
    add("同一批题按整轮截断后，"+"，".join(leaders)+"。四个预算下的名次只作描述，不能用来事后挑选主检验。")
    add('![实际消耗与效率](main_step5/figures/02_tokens.png)')
    add("""### 跑满三轮和首个成功轮即停

四席同步开始，所以部署回放计入首个成功轮的四席，未解题均计三轮。回放与实跑用同一批真实回执，省去后续整轮。部署列是估算，实际支付按全程计算。费用含分摊的未结估算。""")
    add(md('档位|全程条数|即停条数|全程总 token|即停总 token|节省比例|全程元|即停元|每题全程元',
        [[a,z['calls'],h['calls'],num(z['total_tokens']),num(h['total_tokens']),pct(1-h['total_tokens']/z['total_tokens']),yuan(z['accrued_units']),yuan(h['accrued_units']),f'{mean(a):.4f}'] for a in ARMS for z,h in [(curves(a),curves(a,'deploy'))]]))
    add('逐题加回两轮公共前缀后的消耗另列于 [resource_views.csv](main_step5/analysis/resource_views.csv)。这些行表示单独部署某个策略。项目总账仅计一次前缀。逐档的只按已扣款计算的每元效率、输入缓存、推理和本地可见 token 见 [curves.csv](main_step5/analysis/curves.csv)。')
    add("""## 4　团队内部发生了什么

### 保留席、救回和组合分解

在相同题的同一席上，用内点条件下三轮内是否独立交出过证结果，减去同通信条件全留时该席的结果。只统计内点中保留的席，取均值就是保留席溢出。救回指两端都败而内点胜，丢失指至少一端胜而内点败。

组合基准 C 把保留席在全留时、清空席在全清时的过证情况拼为一个参照，任一席成功即记 1。这一步只用于解释结果。相对任一端点的总变化等于组合变化加上实际内点相对组合的增量。表内除溢出外均按题或席计数。""")
    add(md('档位|保留席次|溢出（百分点）|救回|丢失|组合解题 C|C 减全留|C 减全清|实际减 C|超出组合|低于组合',
         [[a,m['hold'],pp(m['S_keep']),m['R'],m['L'],m['C'],m['comp0'],m['comp4'],m['net'],m['gain'],m['harm']] for a in MID for m in [t['mechanism'][a]]]))
    add("""### 能看见的知识，有多少真的用到了

只看前缀已经过证的私有引理，按题合并内核定义等价和限定的对称变形。第一层问清空之后是否还有持有席，第二层问后续证明项是否真的依赖这条知识。证成同句不算推进。宽口径剔除冻结板上已有的等价命题，严格口径再剔除曾公开的命题、十种简单策略任一可解及资源不确定的项。表中严格口径的整题使用指进入整题证明的直接或传递依赖。没有引用命名引理的独立重推不计。""")
    add(md('档位|宽口径可见/总组|宽口径实用|严格可见/总组|严格实用|严格用于整题|严格用于首胜轮|引用同伴冻结引理|引用新增同伴引理',
            [[a,f"{x['accessible']}/{x['groups']}",x['used'],f"{y['accessible']}/{y['groups']}",y['used'],y['full'],y['first'],z['frozen'],z['new']] for a in ARMS for x,y,z in [(v[a+'/outside'],v[a+'/strict'],v[a+'/edges'])]]))
    add("""后两列按直接跨席依赖边计数，同一引理可被多次使用。新同伴引理和未经验证的思路卡是两种不同信号。关通信保留了冻结时共享的内容。符号等价匹配有范围限制，无法度量所有语义相近的提示。

### 策略、截断和错误

延续率比较前缀末轮与后缀首轮的首个可识别战术族，分母只含两边都有标签的席。多样性按每轮四席不同战术族数取均值。同席错复现比较相邻后缀轮的错误签名。同一轮的两席出现同签名，计一对。重复错误为观测指标，不能直接判定来自同伴。""")
    add(md('档位|保留席延续|重置席延续|每轮战术族|每轮不同战术|长度截断|连续同错|同轮同错对',
        [[a,frac(z['keep_same'],z['keep_comparable']) if z['keep_comparable'] else '—',frac(z['reset_same'],z['reset_comparable']) if z['reset_comparable'] else '—',
          f"{z['families']/(3*n):.2f}",f"{z['tactics']/(3*n):.2f}",pct(z['truncated']/(12*n)),z['repeat_error'],z['simultaneous']] for a in ARMS for z in [t['strategy']['main/'+a]]]))
    add('![机制与知识保留](main_step5/figures/03_mechanisms.png)')
    add(f"""## 5　同一批 18 题再做一次

事前锁定的 {rep} 题各完成第二个十档块，四席角色和掩码不变。首次通过 {firstsuccesses} 个题档组合，第二次通过 {repeatwins} 个。共 {frac(f_count,rep*10)} 的题档组合翻转，其中败转胜 {up} 次、胜转败 {down} 次。这里有 18 道独立题，同一题的十个结果相互关联。敏感性列在题内先平均两次结果，未抽到重复的题保留第一次结果，每道题在总平均中始终只占一份。""")
    add(md('档位|重跑子集初次通过|第二次通过|败转胜|胜转败|翻转率|主块成功率|题内平均后',
         [[a,x['first'],x['second'],x['up'],x['down'],pct(x['flip']/rep),pct(w[a]/n,2),pct(x['averaged_twice']/(2*n),2)] for a,x in t['flip'].items()]))
    add('同题先平均之后，'+'，'.join('on2 相对 on'+k+' 相差 '+pp(x['estimate'])+' 个百分点，95% 区间 '+interval(x) for k,x in t['primary_avg'].items())+'。重复块用于判断稳定性，主检验仍用首次完整块。')
    add('![重复块翻转与题内平均](main_step5/figures/04_repeats.png)')
    add(f"""## 6　账单、并发和用时

北京时间 {ts(traffic['start'])} 启动，{ts(traffic['end'])} 停止推理，完整跨度 {hours(traffic['elapsed_s'])} 小时。扣除临时落锁至再次启动的 {hours(restored['suspension_seconds'])} 小时，剩余 {hours(active)} 小时，仍含正常等待、退避、Lean 校验和其他恢复。四层复核完成并关闸时间为 {ts(close['utc'])}。最高同时在途 {traffic['max_requests']} 席，题间最高 {traffic['max_q']} 路，在线核验同时最多 {traffic['max_lean'] if 'max_lean' in traffic else max(map(int,traffic['lean_sec']))} 个进程。单轮从准备到核验结束中位 {traffic['round_total']['median']:.2f} 秒，P90 为 {traffic['round_total']['p90']:.2f} 秒。相邻发出批次开始时间的最小间隔 {traffic['min_stagger']:.3f} 秒。

共 {num(traffic['attempts'])} 次请求尝试，有效 {num(counts['successes'])}，重试 {num(counts['retry_attempts'])} 次。HTTP 429 为 {code.get('429',0)} 次，503 为 {code.get('503',0)} 次，403 为 {code.get('403',0)} 次，未获回执 {counts['unknown_attempts']} 次（含外部取消的 6 次），另有 {counts['no_choice']} 次无法取到首条候选回答。启动或延长两路退避的记录有 {traffic['backoff_events']} 条。中途进程恢复时重新执行 100 秒冷却和至少六个成功批次的条件，见[恢复规则](main_step5/evidence/cooldown_policy.json)。账单标记成功 {counts['provider_successes']} 次、失败 {counts['provider_failures']} 次，另有 {counts['missing_in_provider']} 次未进入服务端计数。账单成功中有 {counts['no_choice']} 次返回体无法提取首个候选，服务端五项用量多次核对均为零增量。此类没有有效回答的记录单列，已补齐对应席位。正常返回候选但内容为空或截断的仍照计有效。见[独立对账](main_step5/evidence/empty_17084.json)。未取得回执的记录保留为缺失，核对成功次数和所有 token 分项后仅补缺席。此前的 403 拒绝涉及 6 个不同席位。每次核查均有至少 4 份只读账单。详见[第一次](main_step5/evidence/gateway_22305.json)、[第二次](main_step5/evidence/gateway_22311.json)和[第三次](main_step5/evidence/gateway_22312.json)核对。完整流水见 [失败台账](main_step5/analysis/retries.csv)。

### 续跑只补了哪些席位

复核 [8,143 项中期索引](main_step5/checkpoint_22214/SHA256SUMS)及原账单后，于北京时间 {ts(restored['restart'])} 启动原三路引擎。启动监视器的第一次本地尝试在发出请求前退出，恢复暂停标记并重新校验后才实发。最终仅补入 M147 的 100 席、M151 的 69 席、M153 的 97 席、M217 和 M293 的各 120 席。此前遭拒的 6 个席位按原请求哈希补齐。续跑共 {num(restored['restored_attempts'])} 次尝试，新增 506 个有效响应、{num(restored['restored_tokens'][-1])} 个总 token，未遇到新 403。续跑前可用 {as_cny(restored['previous_balance'])} 元，到结算时账面减少 {as_cny(resume_delta)} 元。该差额可能包含中期延迟扣款，不当成 506 席单独报价。

原有 22,312 条请求尝试及其用量、5,641 个发起批次、11,333 条账单记录与中期副本逐行一致。已成功的 22,214 席没有重发。见[续跑复核](main_step5/analysis/RestorationAudit.json)与[506 席逐项映射](main_step5/analysis/restored_seats.csv)。

### 为什么最后补了 330 席

16:20 外部中断时，批次日志停在 22,388 席。SQLite 已提交另外两条成功回执 22489 和 22490，共 7,468 个 token。与服务端核对后，断点确认为 22,390 席。另 6 笔在途请求无 HTTP 回执，连续 {cancel['meters']} 次读数证明服务端多计 6 次失败，成功数与五项用量均无未解释的增量。保留原始库和写入日志，6 笔仅标记为本地中断，逐笔表中的 HTTP 0 表示状态码未知，网络延迟和服务端 token 留空，结束时间取首次确认失败读数的时间上界。没有把它们计为有效回答。三路恢复后共尝试 {cancel['new_attempts']} 次，补入 {cancel['new_successes']} 个有效响应、{num(cancel['incremental_tokens'])} 个 token。旧成功回执重发 0 次。M147 一轮的四个回答直接从断点复用，只重做了本地校验。见[恢复账单](main_step5/evidence/transport_22491.json)、[断点](main_step5/checkpoint_22390/boundary.json)与[最后 330 席回执映射](main_step5/analysis/last_330.csv)。

### 验证环境的恢复

服务端重试期间，原先只读借用的 V2 Mathlib 路径不再可用。有一次启动在 Lean 初始化时结束，该次未发模型请求。在主实验目录内用本地压缩缓存和 V2 的只读补包恢复 8,690 个模块，434 个同名包逐字节一致。没有在 V2 目录写入或重新下载。原 5 个校验文件和事前锁定的推理协议哈希不变。复跑 14 项解析测试、6 个正例、14 个负例，320 道主池题的声明和类型指纹与原记录全部一致。另存[运行时核对](main_step5/evidence/recheck_runtime/comparison.json)与[34,760 个编译文件的摘要](main_step5/evidence/runtime_modules.sha256)。后续全量独立重编均使用此隔离副本。

### 校验超时和异常处理

本地有 {len(traffic['verification_recoveries'])} 轮复用已收齐的原始模型回答恢复本地校验，涉及 Lean 等待超时、外部中断或模式匹配指纹复核。M062 的一条整题提交两次超过 140 秒。保持 450,000 心跳上限不变，延长本地读取等待后，Lean 在 203.8 秒返回 ring_nf 无法推进的编译错误。该题下一轮也出现类似枚举，已[单独记录读取期限修订](main_step5/evidence/io_read_limit.json)，将本地回执等待从 140 秒放宽到 900 秒。已返回的付费响应均未重发。涉及超时的失败项在第三层复核中单独纳入，见[本地重验](main_step5/evidence/wall_clock_extra.json)。

M147 的整题回答中出现双重枚举，M042 重复块的引理中出现四个模 9 变量的穷举。至少两次等待 900 秒都无结果的提交按资源上限内未证通处理。全程共 {len(kernel['negative']['limited_items'])} 份进入此类记录，全部纳入离线重验。抽查重验中有 {kernel['negative']['recheck_timeout']} 份再次到达时间上限。超时只能说明未取得过证证据。

### 逐阶段资源""")
    add(md('阶段|前缀块或后缀臂|有效响应|输入未命中|输入命中|输出含推理|其中推理|总 token|已扣分摊元|含待结元|单块含待结元',
       [[label,num(z['n']),num(z['calls']),*[num(z[k]) for k in ('uncached','cached','completion_tokens','reasoning_tokens','total_tokens')],yuan(z['cash_units']),yuan(z['accrued_units']),f"{z['accrued_units']/1e10/z['n']:.4f}"]
        for k,label in [('prefix','前缀'),('main','主块'),('repeat','重复')] for z in [t['account'][k]]] +
        [['总计','—',num(counts['successes']),*[num(j) for j in tok],as_cny(cash['billed']),as_cny(alloc['all_accrued']),'—']]))
    add(f"""服务端总量等于未命中输入、命中输入与输出三者之和。推理 token 是输出的子集。本地用 cl100k_base 单独对消息正文和可见回答计数，分别为 {num(counts['visible'][0])} 和 {num(counts['visible'][1])}。本地口径不含模型内部推理或协议封装。失败尝试的本地输入仍保存在逐笔表，上述总量仅计有效响应。

共取 {num(cash['readings'])} 次费用读数。累计已用从 {as_cny(cash['opening'])} 元到高水位 {as_cny(cash['peak'])} 元。首次新成功及 token 计数变化前出现 {as_cny(cash['carry'])} 元增量，作前期延迟入账单列。它计入本阶段预算警戒，未分给新题。分配给主实验的现金为 {as_cny(cash['billed'])} 元，另有 {alloc['tail_calls']} 条响应的尾款估计 {as_cny(alloc['tail_cny'])} 元，合计估算 {as_cny(alloc['all_accrued'])} 元。账户账面 {as_cny(cash['balance'])} 元，按待结及用量差额取高预留后，保守可用 {as_cny(alloc['remaining'])} 元。

费用接口给出累计值。逐席 token 来自原始响应，逐席人民币金额按实扣增量分摊。按回执结束先后，以累计已扣款对齐累计用量权重。每百万未缓存输入、缓存输入、输出的固定权重分别为 7.026377、0.724626、18.896265。这些是历史估值，分摊的总金额来自实扣。另用逐次增量估计边界进行敏感性核对。{alloc['windows']} 个计费窗口中两种边界估计有 {alloc['ambiguous_cuts']} 处不一致。窗口内按上述权重分摊，保留小数点后十位，累计取整消除尾差。第二条路径直接读取 SQLite，以整数权重和有理数独立还原每个窗口及每笔分摊。汇总现金可精确相加，单席金额仍有分摊误差。最大同时占款 {guard['maximum_hold']:.4f} 元，最大预算占用 {guard['maximum_exposure']:.4f} 元，低于停发线 2,000 元和硬限 2,200 元。已为 Stage 3 保留至少 2,400 元。""")
    add(f"""## 7　四层复核

首笔推理前，末段解析器通过 {prep['parser_cases']} 项单测。仅剥离一次开头的 `by` 或 `:= by`，末段为空时不回退。Lean 4.33.1 接受 {len(prep['positives'])} 个正夹具，拒绝 {len(prep['negatives'])} 个负夹具，主池 320 项静态声明均完成检查。

在第 5,659 次尝试后，M043 的一席在自己的上轮代码中逐字复述了原题声明。原始计数检查将其误判为第二个目标，发送前停发。[增补记录](main_step5/evidence/echo_amendment.json)和[代码差异](main_step5/evidence/echo_code.diff)另存封存。新检查要求目标首段、同题同臂同席回执、冻结状态和完整请求一致，且额外声明全部是原题在私有历史中的逐字复述。补测通过 1 个正例、10 个反例。共 {len(safety['same_seat_quotes'])} 次尝试含这种自引，均独立复核。未改提示、计费参数、入组和评分规则，未重做成功请求。

M118 与 M099 涉及元组模式匹配。{kernel['contextual_rechecks']} 份完整证明在已有引理环境中的原始表达式指纹与空白环境不同。库中原声明和类型指纹未改。每份均保留带前置引理的原始编译，再把原依赖作为局部引理置于原声明之下，使用同一证明体重新编译。两种形式都必须经独立内核等价和公理检查，且局部形式必须逐项匹配事前指纹。评分只计一次，跨席依赖按原始环境取证。详见[M118 差异说明](main_step5/evidence/matcher_boundary.json)、[M099 正负夹具](main_step5/evidence/matcher_second.json)和[洁净指纹证书](main_step5/audit/declaration_checks.json)。

1. [输入与隔离](main_step5/analysis/InputIsolation.json)逐字节重建 {num(safety['wire_checks'])} 个请求，复算冻结和每轮快照。关通信检查 {num(safety['off_checked'])} 条有效响应对应输入，新增同伴卡为零。跨臂串用为零，输入来源仅有主池纯题面、固定提示、同一分支历史及公开卡。参考证明未读取。旧封存按文件标识、大小和时间戳等元数据检查，避免打开参考和留出内容。
2. [执行与账单](main_step5/analysis/BillingAudit.json)对照 SQLite 原始回执与只含数值的费用日志。正向高水位、反向差分和五项用量一致。逐席一次成功，整臂配额均完整。[资源交叉核对](main_step5/analysis/Resources.json)另核每题、每轮、每臂、首胜轮及重连缺口。
3. [独立 Lean 重验](main_step5/analysis/MainStep5Audit.json)重新编译 {num(kernel['counts']['full'])} 份完整证明和 {num(kernel['counts']['lemma'])} 份辅助引理。共 {num(kernel['accepted'])}/{num(kernel['claims'])} 份过证，均经独立命题声明、原声明哈希和内核定义等价检查。每个任务从干净 Mathlib 环境开始。本次终验另起 {kernel['shards']} 个独立 Lean 编译进程，全部晚于最后一席停发。中期已过证的部分也重新编译，另核对[进程时间与原始证书](main_step5/analysis/CloseoutCheck.json)。无 sorry、admit 和额外公理，仅允许 propext、Classical.choice、Quot.sound。失败项覆盖 {kernel['negative']['strata']} 层，共抽查 {kernel['negative']['sampled']} 条，其中 {kernel['negative']['methods'].get('fresh-lean',0)} 条送入新 Lean 进程，意外通过 0 条。
4. [双路统计](main_step5/analysis/DualStatistics.json)分别从事件文件与原始 SQLite 回执及独立内核证书起算。全套主指标、六项交互、翻转、策略与私有知识指标共比较 {num(obj['scalar_comparisons'])} 个标量，零容差、零差异。知识分组共用内核等价证据，分别按事件依赖和洁净证书依赖复算。""")
    add(f"""## 8　关闸与复现入口

`MAIN_STEP5_CLOSED` 已生效。禁用网络、认证和套接字的拦截测试覆盖 {num(deny['attempts'])} 个历史请求，在 3 条派发路径共拦截 {num(deny['attempted_routes'])} 次，并实测 {len(deny['blocked'])} 个入口或守门函数，网络与凭证访问均为零。依照续跑授权，未导入或运行单席诊断脚本。其首条检查和继承的入口通过源码哈希、语法树及共用守门函数的实际拦截结果核对。见 [拦截证据](main_step5/analysis/NetworkDenial.json)。

- [事前方案](main_step5/PROTOCOL.md) · [锁定计划](main_step5/data/plan.json) · [进度](main_step5/PROGRESS.md)
- [逐笔调用](main_step5/analysis/calls.csv) · [逐轮](main_step5/analysis/rounds.csv) · [逐臂](main_step5/analysis/arms.csv) · [逐题](main_step5/analysis/questions.csv) · [胜负矩阵](main_step5/analysis/matrix.csv)
- [等预算回放](main_step5/analysis/equal_tokens.csv) · [交互](main_step5/analysis/gamma.csv) · [机制](main_step5/analysis/mechanism.csv) · [知识机会](main_step5/analysis/knowledge_opportunities.csv) · [重复](main_step5/analysis/flip.csv)
- [目录和复核说明](main_step5/README.md) · [SHA-256 索引](main_step5/SHA256SUMS) · [Stage 3 冻结稿](STAGE3_PRIOR_PLAN.md)

事前计划 SHA-256 为 `{close['plan']}`。入组名单 SHA-256 为 `{close['selection']}`。""")
    return '\n\n'.join(doc)+'\n'
if __name__=='__main__':
    path=V3/'MAIN_STEP5_REPORT.md';path.write_text(report());signal('report',fhash(path))
