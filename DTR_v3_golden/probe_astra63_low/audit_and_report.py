#!/usr/bin/env python3
"""No network or model calls. Rebuild prompts and Lean jobs from sealed inputs."""
import sys
sys.dont_write_bytecode=True
from run_probe import *
from run_smoke import PING,limit
from verifier import AX,prepare,source,check_target
from certify import case,certify
from statistics import mean

CERT=AUDIT/'independent_certification.json'
REPORT=ROOT/'PROBE_ASTRA63_LOW_REPORT.md'
STEP_SHA='6a53af12a6110fff4f0526506843a1c3231d917d649a48f57e0de26ff476e7a7'
def step():
    path=ROOT.parent/'PROBE_REPORT.md'
    require(fhash(path)==STEP_SHA,'step-5 baseline changed')
    text=path.read_text(encoding='utf-8')
    rows={}
    for l in text.splitlines():
        if re.match(r'^\| P\d\d',l):
            cells=[v.strip() for v in l.strip('|').split('|')]
            rows[cells[0][:3]]=[v=='✓' for v in cells[1:7]]
    require(len(rows)==7 and all(t in text for t in ('447/447','2/128','0/504','18.55','20 分 54 秒','43.75%')),'comparison drift')
    return rows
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
            self.jobs.append((case(tag,q,job['items']),r))
        return r

def independently(jobs):
    version=check_version()
    records=[]
    # Certify.lean imports Mathlib independently of WorkerExact.lean. Each case
    # starts from the original imported environment, with dependencies re-elaborated.
    for offset in range(0,len(jobs),48):
        block=jobs[offset:offset+48]
        cache=DATA/'certified'/(sha([fhash(ROOT/'lean_env/Certify.lean'),version,block])+'.json')
        if cache.exists():rows=read(cache)
        else:
            rows=certify([x for x,_ in block])
            pin(cache,rows)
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
        require(b['tool_count']==0 and not b['unknown'],'tool or unknown event '+d.name)
        kind=a['meta']['kind']
        require(a['argv']==argv(kind=='heartbeat'),'argv drift')
        if kind!='seat':
            require((kind=='heartbeat' and a['prompt']==PING and b['text'].strip()=='OK') or
                    (kind=='smoke' and d.name=='smoke' and a['prompt']==SMOKE and five(b['text'])),'control prompt')
            require(b['ok'],'control failed')
            seen.add(d.name)
        receipts[d.name]=b;identities[d.name]=a
    require('baseline' in seen and 'smoke' in seen,'missing smoke')
    samples=[read(BASE)]+[read(p) for p in (DATA/'quota').glob('*.json')]
    require({s['key'] for s in samples}==seen-{'smoke'},'missing quota sample')
    for s in samples:
        require(s['thread']==receipts[s['key']]['thread'] and s['window_minutes']==10080,'sample drift')
        if limit(samples[0],s):require(STOP.exists() and read(STOP)['sample']==s,'quota guard missed')
    if PLAN.exists():
        plan=select();require(read(PLAN)==plan,'selection drift')
    else:plan={'unsolved':[]}
    for p in QS:
        for a in ['prefix']+(plan['allocation'][p]['order'] if p in plan['unsolved'] else []):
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
    if END.exists():
        require(PLAN.exists() and len(events)==128+72*len(plan['unsolved']),'incomplete experiment')
        for label,n in [('A',16),('B',len(plan['unsolved']))]:
            for j in range(0,n,4):
                require(f'{label}-{min(j+4,n):02}' in receipts,'missing heartbeat')
    return events,jobs,receipts,sorted(samples,key=lambda s:s['timestamp'])
def ratio(n,d):return f'{n}/{d}（{100*n/d:.2f}%）' if d else '无分母'
def dist(rows):
    vals=[sum(x) for x in rows.values()]
    return [sum(x[i] for x in rows.values()) for i in range(6)]+[vals.count(0),vals.count(6),sum(0<x<6 for x in vals)]
def table(headers,rows):
    return '\n'.join('| '+' | '.join(map(str,line))+' |' for line in [headers,['---']*len(headers)]+rows)
def report(events,receipts,samples,cert):
    step5=step()
    def group(p,a):return [e for e in events if e['question']==p and e['arm']==a]
    def won(p,a):return any(e['verified'] for e in group(p,a))
    finished=[p for p in QS if len(group(p,'prefix'))==8]
    unsolved=[p for p in finished if not won(p,'prefix')]
    n=len(finished);k=n-len(unsolved);success=k==16
    rows={p:[won(p,a) for a in ARMS] for p in unsolved if all(len(group(p,a))==12 for a in ARMS)}
    base=samples[0];last=samples[-1];b=base['used_percent'];z=last['used_percent'];delta=z-b
    consistent=last['resets_at']==base['resets_at'] and delta>=0
    status='已完成' if END.exists() else ('额度停发' if STOP.exists() else '部分结果')
    duration=(read(END)['end'] if END.exists() else datetime.datetime.fromisoformat(receipts[last['key']]['ended']).timestamp())-read(STAGE)['start']
    elapsed=[read(p) for p in (DATA/'timing').glob('*.json')]
    known=[e for e in events if e['truncated'] is not None]
    off=sum(e['arm'].startswith('off') for e in events)
    calls=len(receipts);total=len(events)
    pk=[
        ['前缀解出率',ratio(k,n),'9/16（56.25%）'],
        ['前缀未解／入组率',ratio(n-k,n),'7/16（43.75%）'],
        ['前缀解完 16 题','是' if success else '否' if n==16 else '待定','否'],
        ['六档均已跑满',len(rows),7]]
    for l,x,y in zip(list(ARMS)+['全败（死题）','全胜','分歧（1 至 5 档成功）'],dist(rows),dist(step5)):
        pk.append([l,ratio(x,len(rows)),ratio(y,7)])
    pk.extend([
        ['五标记完整且有内容',ratio(sum(e['five_tag'] for e in events),total),'原报告未列'],
        ['显式截断／有结束标识',ratio(sum(e['truncated'] for e in known),len(known))+f'，未知 {total-len(known)} 条','2/632（前缀 2，后缀 0）'],
        ['工具事件／全部尝试',f'0 次，审计 {calls} 条（含心跳和冒烟）','未列工具事件'],
        ['输入白名单重建',f'{calls}/{calls}','643/643'],
        ['关通信无新增同伴卡',ratio(off,off),'252/252'],
        ['洁净复验',ratio(cert['passed'],cert['claims']),'447/447（整题 168，引理 279）'],
        ['有效解题响应',total,632],
        ['前缀至停发（含暂停）',f'{duration:.1f} 秒' if duration>=0 else '未开始','1254 秒（三路）'],
        ['四席轮均值（模型／含验真）',('%.2f / %.2f 秒'%(mean(x['returned']-x['start'] for x in elapsed),mean(x['end']-x['start'] for x in elapsed))) if elapsed else '无','12.01 / 18.55 秒'],
        ['Codex 周占用',f'{b:g}% → {z:g}%（净增 {delta:g} 个百分点）' if consistent else '跨窗口，无法相减','不适用']])
    tok=[]
    for name,field in [('输入（含缓存）','input_tokens'),('未缓存输入','uncached_input_tokens'),('缓存输入','cached_input_tokens'),('输出（含思考）','output_tokens'),('思考','reasoning_output_tokens'),('总量','total_tokens')]:
        vals=[e['usage'][field] for e in events]
        tok.append([name,sum(vals),f'{mean(vals):.2f}' if vals else '无',sum(r['usage'][field] or 0 for r in receipts.values()),'未列'])
    tok.append(['单席墙钟秒',round(sum(e['elapsed_ns'] for e in events)/1e9,2),round(mean(e['elapsed_ns'] for e in events)/1e9,2) if events else '无','—','未列'])
    def outcome(p,d,won_prefix):
        if p in d:return ''.join('✓' if v else '×' for v in d[p])
        return '前缀解出' if won_prefix else '未完成'
    detail=[[p,outcome(p,rows,p in finished and p not in unsolved),outcome(p,step5,p not in step5)] for p in QS]
    est=[]
    if END.exists() and n==16 and consistent:
        for m in (60,150):
            mult=m/16
            est.append([m,round(mult*len(unsolved),1),round(mult*total),f'{duration*mult/3600:.2f} 小时',
                       f'{delta*mult:.2f} 个百分点' if delta>0 else '读数未变化，无法定量'])
    forecast=table(['起始题数','预计未解题数','有效席次','耗时','周占用净增'],est) if est else '未获得同一额度窗口内完整的 16 题数据，暂不外推。'
    verdict='16 题都在前两轮解出，后缀没有调用。' if success else f'完成前缀的 {n} 题中解出 {k} 题，留下 {n-k} 题。六档统计只纳入六档都跑满的题。'
    extras=sum(not r['usage_complete'] for r in receipts.values())
    write(REPORT,f"""# DTR v3 · Astra 6.3 low 对比探针（{status}）

{verdict} 后缀分母由各模型自己的前缀决定。题目构成会变，不能只看六档胜率给模型排名。

{table(['指标','gpt-6.3-astra (low)','step-5'],pk)}

## 同题明细

六个符号依次对应 on0、on2、on4、off0、off2、off4。✓ 表示该档有整题证明通过。

{table(['题号','Astra','step-5'],detail)}

## 用量与速度

{table(['项目','解题总量','每条有效解题响应均值','全部调用已知合计','step-5'],tok)}

输入已含缓存，输出已含思考。缺少完整用量回执的尝试有 {extras} 次。辅助计数单位为 {UNIT}。截断只认明确的结束标识。
周额度从 {base['timestamp']} 量到 {last['timestamp']}，窗口为 10080 分钟。心跳刷新的是账户占用，包含同期其他会话的影响和计量取整，无法单独归因。每四题检查一次，批内可能越过阈值。

## 放大到 60 和 150 题

{forecast}

按相同题目构成、未解比例、并发和六档方案线性外推，估算不含最后的独立复验。若读数有 1 个百分点误差，两个规模的外推会分别相差 3.75 和 9.38 个百分点。建议先分批跑 60 题并校准，预计超过剩余预算就停。全解时无法从本次数据推算跑六档的额外成本。

## 验真与可比性

整题 {cert['full']} 份、引理 {cert['claims']-cert['full']} 份逐条重编。审计从封存题面、角色模板、本席历史与可见卡重建所有提交文本，未发现本地参考证明输入。审计范围为本脚本提交内容及 CLI 可见事件。

对照来自 [原报告](../PROBE_REPORT.md)。正式题沿用 TIP / NOTE / FACT / JUSTIFY / PROOF，剥离开头一层 `:= by`。原报告保留旧解析成绩。所有未解题都进六档，若超过 10 题就与原抽样约定有差异。Codex CLI 未复刻 step-5 的 seed、温度和 4096 上限。字符回退时裁剪长度也可能不同。
""")
def audit():
    try:
        events,jobs,receipts,samples=reconstruct()
        version,records=independently(jobs)
        totals=dict(status='passed' if all(r['passed'] for r in records) else 'failed',
                    lean=version,claims=len(jobs),passed=sum(r['passed'] for r in records),
                    full=sum(r['tag'].endswith('.full') for r in records),records=records,
                    calls=len(receipts),tool_events=0,rebuilt_inputs=len(receipts),
                    off_new_cards=0,off_seats=sum(e['arm'].startswith('off') for e in events))
        put(CERT,totals)
        require(totals['status']=='passed','independent checks failed')
        report(events,receipts,samples,totals)
        print('Audit PASS',len(records),'claims;',len(receipts),'calls;',REPORT)
    except Exception as exc:
        put(AUDIT/'audit_error.json',dict(time=now(),error=str(exc)[:300]))
        raise
if __name__=='__main__':
    with exclusive():audit()
