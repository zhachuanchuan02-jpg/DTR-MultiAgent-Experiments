#!/usr/bin/env python3
"""No network or model calls. Rebuild prompts and Lean jobs from sealed inputs."""
import sys
sys.dont_write_bytecode=True
from run_hard_probe import *
from transport import PING,limit
from verifier import AX,prepare,source,check_target
from certify import case,certify
from statistics import mean

CERT=AUDIT/'independent_certification.json'
REPORT=ROOT/'HARD_PROBE_REPORT.md'
class ReplayVerifier:
    def __init__(self,e,jobs):
        self.e=e;self.jobs=jobs
    def verify(self,q,body,visible,side=None):
        which='lemma' if side else 'full'
        r=copy.deepcopy(self.e[which])
        require(isinstance(r,dict),'missing check')
        if r['ok']:
            job=prepare(q,body,visible,side)
            tag=self.e['attempt']+'.'+which
            it=job['items'][-1]
            require(r['source_sha']==sha(source(job)) and r['items']==job['items'] and
                    r['decl_sha']==q['decl_sha'] and r['exact_decl']==sha('theorem {name} {binders} : {goal} := by'.format(**it)),
                    'declaration drift '+tag)
            require(side or r['exact_decl']==q['decl_sha'],'original statement changed')
            require(side or r['proofs'][-1]['type_hash']==q['type_hash'],'target type hash')
            self.jobs.append((case(tag,q,job['items']),r))
        return r

def independently(jobs):
    version=check_version()
    records=[]
    # Certify.lean imports Mathlib independently of WorkerExact.lean. Each case
    # starts from the original imported environment, with dependencies re-elaborated.
    for offset in range(0,len(jobs),48):
        block=jobs[offset:offset+48]
        rows=certify([x for x,_ in block])
        require(len(rows)==len(block),'batch length')
        for (c,v),r in zip(block,rows):
            ok=r.get('ok') and r.get('literalHeader') and r.get('forallKernel') and r['tag']==c['tag']
            if ok:
                a=r['reports'];b=v['proofs']
                ok=len(a)==len(b) and all(x['name']==y['name'] and x['type_hash']==y['type_hash'] and
                    set(x['axioms'])==set(y['axioms']) and set(x['axioms'])<=AX and
                    set(x['deps'])==set(y['deps']) for x,y in zip(a,b))
            records.append(dict(tag=c['tag'],passed=bool(ok),decl_sha=v['decl_sha'],exact_decl=v['exact_decl'],
                                source_sha=v['source_sha'],result=r))
    return version,records
def reconstruct():
    require(read(DATA/'config.json')==seal_config(),'configuration changed')
    receipts={};identities={};seen=set();events=[];jobs=[];used=set()
    for d in sorted(CALLS.iterdir()):
        b=replay(d)
        a=read(d/'request.json')['identity']
        # Inspect every event including intermediate messages. Record guesses
        # separately from text the host actually sent.
        b['event_mentions']=sum(suspicious(str(json.loads(line))) for line in
                                (d/'events.jsonl').read_text().splitlines())
        b['event_lines']=len((d/'events.jsonl').read_text().splitlines())
        require(b['tool_count']==0 and not b['unknown'],'tool or unknown event '+d.name)
        require(not suspicious(a['prompt']),'source label in prompt')
        kind=a['meta']['kind']
        require(a['argv']==argv(kind=='heartbeat'),'argv drift')
        if kind!='seat':
            require(kind=='heartbeat' and a['prompt']==PING and b['text'].strip()=='OK','control prompt')
            require(b['ok'],'control failed')
            seen.add(d.name)
        receipts[d.name]=b;identities[d.name]=a
    require('baseline' in seen,'missing baseline')
    require({x.relative_to(DATA) for x in DATA.rglob('*.jsonl')}=={Path('calls')/n/'events.jsonl' for n in receipts},'unexpected event file')
    samples=[read(BASE)]+[read(p) for p in (DATA/'quota').glob('*.json')]
    require({s['key'] for s in samples}==seen,'missing quota sample')
    for s in samples:
        require(s['thread']==receipts[s['key']]['thread'] and s['window_minutes']==10080,'sample drift')
        if limit(samples[0],s):require(STOP.exists() and read(STOP)['sample']==s,'quota guard missed')
    if PLAN.exists():
        plan=select();require(read(PLAN)==plan,'selection drift')
    else:plan={'selected':[]}
    for p in QS:
        for a in ['prefix']+(plan['allocation'][p]['order'] if p in plan['selected'] else []):
            priv,old,origin=initial(p,a,plan);board=[];hist=[]
            for r in ([1,2] if a=='prefix' else [3,4,5]):
                path=rd(p,a,r)
                if not path.exists():break
                used.add(path.name)
                x=read(path);out=[]
                for i in SEATS:
                    e=x['events'][i-1];req=prompt_for(p,a,r,i,priv,old,board)
                    require(not a.startswith('off') or not req[1]['new_peers'],'off communication')
                    attempt=e['attempt'];j=int(attempt.split('-')[-1])
                    require(j in range(4),'retry count')
                    for k in range(j+1):
                        name=key(p,a,r,i)+'-'+str(k)
                        ident=dict(key=name,prompt=req[0],argv=argv(False),meta=dict(req[1],attempt=k))
                        require(ident==identities[name] and name not in seen,'unapproved input '+name)
                        b=receipts[name];seen.add(name)
                        metrics=read(CALLS/name/'metrics.json')
                        require(metrics==dict(**req[1],attempt=k,usage=b['usage'],exit_code=b['exit_code'],
                            output_local=count(b['text']),tool_count=b['tool_count'],elapsed_ns=b['elapsed_ns'],
                            five_tag=parse(b['text'])['compliant'],truncated=b['truncated'],valid=b['ok'],
                            lean_record=path.name if b['ok'] else None),'metrics drift')
                        require((k==j and b['ok'] and attempt==name) or (k<j and b['retryable']),'retry mismatch')
                    result=process(ReplayVerifier(e,jobs),p,a,r,i,req,b,priv,board)
                    out.append(result);events.append(e)
                rebuilt=barrier(out,origin)
                require(rebuilt==x,'round drift '+path.name)
                hist.append(x);priv=x['priv'];board=x['board']
            if a=='prefix' and len(hist)==2:
                require(read(fr(p))==freeze(p,priv,board,hist),'snapshot drift')
    require(used=={p.name for p in ROUNDS.glob('*.json')} and seen==set(receipts),'unaccounted rounds or attempts')
    for s in samples:
        if limit(samples[0],s):
            require(all(b['started']<=receipts[s['key']]['started'] for b in receipts.values()),'dispatch after stop')
    intervals=sorted((t,delta) for b in receipts.values() for t,delta in [(b['started'],1),(b['ended'],-1)])
    active=0
    for _,delta in intervals:
        active+=delta
        require(active<=8,'in-flight seat limit')
    if END.exists():
        require(PLAN.exists() and len(events)==192+72*len(plan['selected']),'incomplete experiment')
        for label,n in [('A',24),('B',len(plan['selected']))]:
            for j in range(0,n,4):
                require(f'{label}-{min(j+4,n):02}' in receipts,'missing heartbeat')
    return events,jobs,receipts,sorted(samples,key=lambda s:s['timestamp'])
def ratio(n,d):return f'{n}/{d}（{100*n/d:.2f}%）' if d else '无分母'
def table(headers,rows):
    return '\n'.join('| '+' | '.join(map(str,line))+' |' for line in [headers,['---']*len(headers)]+rows)

ZH=dict(alg='代数/不等式',num='数论',dis='组合/离散',fun='函数/分析')
METRICS=('output_tokens','reasoning_output_tokens','total_tokens')
def summary(rows):
    winners=[e for e in rows if e['verified']]
    minima={k:min((e['usage'][k] for e in winners),default=None) for k in METRICS}
    cost={k:0 for k in METRICS}
    for j in range(0,len(rows),4):
        group=rows[j:j+4]
        require(len({(e['arm'],e['round']) for e in group})==1 and len(group)==4,'round ordering')
        for k in cost:cost[k]+=sum(e['usage'][k] for e in group)
        if any(e['verified'] for e in group):break
    return dict(minima=minima,first_cost=cost if winners else None,
                winners=[e['attempt'] for e in winners],seats=len(rows))
def budgets(cohort):
    out=[]
    for metric,limits in [('output_tokens',[250,400,600,1000]),('reasoning_output_tokens',[100,250,500,1000]),
                          ('total_tokens',[1500,2500,4000,8000]),('sum_output_tokens',[1000,2000,4000,8000,16000,32000,64000]),
                          ('sum_total_tokens',[8000,16000,32000,64000,128000,256000])]:
        cumulative=metric.startswith('sum_')
        key=metric.removeprefix('sum_')
        costs={p:x['first_cost'][key] if cumulative else x['minima'][key] for p,x in cohort.items() if x['winners']}
        for n in limits:
            miss=[p for p,c in costs.items() if c>n]
            out.append([metric,n,ratio(len(costs)-len(miss),len(cohort)), '、'.join(miss) or '—'])
        out.append([metric,'本次不限',ratio(len(costs),len(cohort)),'—'])
    return table(['指标','上限 ≤','题目通过率','本次能解而上限内未见成功的题'],out)
def report(events,receipts,samples,cert):
    rows=[];prefix={};extended={};details={}
    plan=read(PLAN) if PLAN.exists() else dict(selected=[],allocation={})
    groups=collections.defaultdict(list)
    for e in events:groups[e['question'],e['arm']].append(e)
    def show(v):return ' / '.join(str(v[k]) if v[k]!=None else '—' for k in METRICS)
    for p,q in QS.items():
        a=groups[p,'prefix']
        counts=[sum(e['verified'] for e in a if e['round']==r) if len(a)>=4*r else None for r in [1,2]]
        base=summary(a)
        if len(a)==8:prefix[p]=base
        outcome=('未完成' if len(a)!=8 else '第 1 轮解出' if counts[0] else '第 2 轮才解' if counts[1] else '前缀未解')
        marks={arm:('✓' if any(e['verified'] for e in groups[p,arm]) else '×') if len(groups[p,arm])==12 else '—' for arm in ARMS}
        extra=[e for arm in plan['allocation'].get(p,{}).get('order',[]) for e in groups[p,arm]]
        combined=summary(a+extra)
        suffix='—'
        if len(extra)==72:
            extended[p]=combined
            n=list(marks.values()).count('✓')
            suffix='六档分歧（黄金候选）' if 0<n<6 else '六档全败' if n==0 else '六档全解'
        elif p in plan['selected']:suffix='未完成'
        elif outcome=='前缀未解':suffix='未抽取' if PLAN.exists() else '待选'
        details[p]=dict(round_hits=counts,prefix=base,arms=marks,observed=combined,outcome=outcome,suffix=suffix)
        rows.append([p,q['difficulty'],ZH[q['domain']],*[x if x!=None else '—' for x in counts],outcome,
                     show(base['minima']),''.join(marks.values()),suffix,show(combined['minima'])])
    put(AUDIT/'per_question.json',details)
    picked=lambda k,v:'、'.join(p for p,x in details.items() if x[k].startswith(v)) or '无'
    fmt=lambda k:f'{mean(e["usage"][k] for e in events):.1f}' if events else '—'
    secs=f'{mean(e["elapsed_ns"] for e in events)/1e9:.2f}' if events else '—'
    start,end=samples[0],samples[-1]
    net=f"{end['used_percent']-start['used_percent']:+.2f} 个百分点" if end['resets_at']==start['resets_at'] else '跨窗口，不可比'
    status='额度停发' if STOP.exists() else '已完成' if END.exists() else '中途快照'
    lines=['# gpt-6.3-astra（low）高难 Lean 探针',f'{status}。完整前缀 {len(prefix)}/24 题，完整六档 {len(extended)}/{len(plan["selected"])} 题。未完成的题不计为失败。',
           '## 哪些题本次未解',
           '前缀八席均未解的题为 '+picked('outcome','前缀未解')+'。',
           '六档全败的题为 '+picked('suffix','六档全败')+'。六档结果分歧的题为 '+picked('suffix','六档分歧')+'。',
           'R1 和 R2 各列给出当轮成功席数（满分 4）。六档依次为 on0、on2、on4、off0、off2、off4，✓ 表示至少一席通过，× 表示 12 席全败，— 表示无完整观测。最小值按输出 / 思考 / 总 token 排列，三项独立取最小值，可能来自不同成功席。',
           table(['题','档','领域','R1','R2','前缀','前缀最小值','六档','后续','全部已测最小值'],rows),
           '## 哪些题在给定预算下没有成功样本',
           '下表用已返回的完整响应做事后筛选。单席按成功响应的各项用量单独筛选，允许利用先前反馈。累计按整轮四席计费，到首次成功轮为止，含同轮失败席。分母为相应队列全部完整题。未实际截断生成，也未模拟截断后的反馈或重试，无法据此断言模型在硬上限下必然失败。',
           'output_tokens 包含 reasoning_output_tokens，total_tokens 取事件中的输入加输出，含缓存输入，若有上报总量则核对。sum_ 表示整题累计。只统计有效求解席，心跳和失败的传输重试单列。',
           '### A 阶段全体完整前缀',budgets(prefix) if prefix else '尚无完整前缀。']
    if extended:
        lines+=['### B 阶段完整样本，含共用前缀一次',
                '按每题预先冻结的六档运行次序累计，分别从同一前缀启动，各档之间不传递证明。这里衡量整套探针找到第一份证明的成本。该子集仅取前缀未解题，不能外推到全库。',budgets(extended)]
    lines+=['## 额度和审计',
            f"周占用从 {start['used_percent']}% 到 {end['used_percent']}%，净变化 {net}。起止心跳时间为 {start['timestamp']} 和 {end['timestamp']}。这是账户级变化，可能含并行活动和取整。批间采样无法保证批内不越线。",
            f"有效席位 {len(events)}，其余心跳及重试 {len(receipts)-len(events)} 次。单席平均输出 {fmt(METRICS[0])}、思考 {fmt(METRICS[1])}、总计 {fmt(METRICS[2])} token，平均调用耗时 {secs} 秒。五段格式合规 {ratio(sum(e['five_tag'] for e in events),len(events))}。",
            f"已逐条重放 {len(receipts)} 份 JSONL。工具事件 0，求解输入原题名或外部参考解答注入 0，off 新增同伴卡 0。按白名单输入和已记录的模型输出逐字重建，无法判断模型是否从训练中记得题目。输出中命中来源标识或原解指纹的事件有 {cert['mentions']} 条。",
            f"Lean 4.33.1 独立复编通过 {cert['passed']}/{cert['claims']}，其中整题 {cert['full']} 份，辅助引理 {cert['claims']-cert['full']} 份。声明和依赖已复核，无 sorry 或白名单外公理。",
            '## 正式题库建议','优先复测六档分歧题，交换席位并重复独立前缀，以区分换人效应和抽样波动。六档全败题应先补齐人工 Lean 证明，再纳入极难组。对预算敏感题，用相同题集随机分配真实输出上限重跑，单列协议失败和数学失败。']
    if STOP.exists():lines.insert(2,'停发原因为 '+read(STOP)['reason']+'。')
    write(REPORT,'\n\n'.join(lines)+'\n')
def audit():
    events,jobs,receipts,samples=reconstruct()
    version,records=independently(jobs)
    count=sum(bool((e[k] or {}).get('ok')) for e in events for k in ['lemma','full'])
    require(count==len(jobs),'missing successful claim')
    c=dict(lean=version,claims=count,passed=sum(x['passed'] for x in records),full=sum(e['verified'] for e in events),
           receipts=len(receipts),tools=0,unapproved_inputs=0,off_new_peer_cards=0,
           mentions=sum(b['event_mentions'] for b in receipts.values()),
           event_lines=sum(b['event_lines'] for b in receipts.values()),records=records)
    put(CERT,c)
    require(c['passed']==count,'independent certification failed')
    report(events,receipts,samples,c)
    print('Audited',len(events),'seats,',count,'proofs.',REPORT)
if __name__=='__main__':
    with exclusive():
        require(BASE.exists(),'No host baseline. Run run_hard_probe.py on the host first.')
        audit()
