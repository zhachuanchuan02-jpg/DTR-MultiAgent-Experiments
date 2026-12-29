import sys
sys.dont_write_bytecode=True
from run_phase1_probe import *
from transport import PING,limit,session_sample

CERT=AUDIT/'independent_certification.json'
REPORT=ROOT/'PHASE1_PROBE_REPORT.md'

def rate(count,total):return f'{count}/{total} ({100*count/total:.1f}%)' if total else '—'

def report(events,plan,samples,calls,cert):
    by=collections.defaultdict(list)
    for event in events:by[event['question'],event['arm']].append(event)
    def won(ident,arm):return any(event['verified'] for event in by[ident,arm])
    def cell(ident,arm):
        batch=by[ident,arm]
        return ('✓' if won(ident,arm) else '×') if len(batch)==(8 if arm=='prefix' else 12) else '—'
    def wins(ident):return sum(won(ident,arm) for arm in ARMS)
    prefix=[ident for ident in QS if len(by[ident,'prefix'])==8]
    suffix=[ident for ident in prefix if all(len(by[ident,arm])==12 for arm in ARMS)]
    title='额度停止 · 仅已观测数据' if STOP.exists() else '已完成'
    output=['# DTR v4 · 方案 B 校准探针 · '+title,'',f"{MODEL} / low；独立验真：整题 {cert['full']} 席，辅助引理 {cert['lemmas']} 条。回放 {len(calls)} 次调用，含心跳、冒烟及失败重试。",
            '输入逐字重建与脱敏指纹检查通过，未见工具事件、关通信新增同伴卡或主池输入。仅证明可见日志及脚本读路径的边界，不证明系统调用层隔离或模型未背题。',
            '', '## 分题源战况','', '未解率分母为已完成前缀；死题（0/6）与分歧黄金题（1–5/6）分母为六臂均完成的题。分层抽样，不外推总体难度。','',
            '|来源|前缀未解|六档死题|六档分歧黄金|六档全解|','|---|---:|---:|---:|---:|']
    advice=[]
    for source in sorted({row['source'] for row in metadata().values()})+['合计']:
        ids=[ident for ident in prefix if source=='合计' or metadata()[ident]['source']==source]
        selected=[ident for ident in suffix if ident in ids]
        lost=sum(not won(ident,'prefix') for ident in ids)
        dead=sum(wins(ident)==0 for ident in selected);gold=sum(0<wins(ident)<6 for ident in selected)
        output.append(f'|{source}|{rate(lost,len(ids))}|{rate(dead,len(selected))}|{rate(gold,len(selected))}|{rate(len(selected)-dead-gold,len(selected))}|')
        if source!='合计' and len(selected)>=3 and dead==len(selected):advice.append(source+' 六臂样本全部未解，建议另开较低难度补测')
        if source!='合计' and len(ids)>=4 and not lost:advice.append(source+' 前缀全部解出，建议另开更难样本补测')
    output+=['','## 20 题明细','', '✓ 至少一席通过；× 全部席失败；— 未完成或未抽中。','',
             '|题号|领域|来源|前缀|'+'|'.join(ARMS)+'|','|---|---|---|'+'---|'*7]
    for ident,row in QS.items():
        output.append('|'+ '|'.join([ident,row['domain'],metadata()[ident]['source']]+[cell(ident,arm) for arm in ('prefix',*ARMS)])+'|')
    output+=['','## 输出截断曲线','', '按回执 output_tokens（含推理）事后删失，不是限额重跑。完整路径为前缀或前缀+单臂；累计按轮、席号排序，包含前缀成本。单席列检查获胜席及此前各轮全部席，防止使用已截断的上游消息。','',
             '|单席上限|前缀解题|后缀解题臂次|整路径累计上限|前缀解题|后缀解题臂次|','|---:|---:|---:|---:|---:|---:|']
    paths=[[by[ident,'prefix'] for ident in prefix],[by[ident,'prefix']+by[ident,arm] for ident in suffix for arm in ARMS]]
    def under(batch,cap,cumulative):
        total=0;previous=0;current=0;turn=0
        for event in batch:
            if event['round']!=turn:previous=current;turn=event['round']
            size=event['usage']['output_tokens'];total+=size;current=max(current,size)
            if event['verified'] and (cap is None or (total if cumulative else max(previous,size))<=cap):return True
        return False
    for single,aggregate in zip([250,400,600,1000,None],[2000,3200,4800,8000,None]):
        cells=[]
        for cap,cumulative in [(single,False),(aggregate,True)]:
            cells.append(str(cap or '不限'))
            cells.extend(rate(sum(under(batch,cap,cumulative) for batch in group),len(group)) for group in paths)
        output.append('|'+'|'.join(cells)+'|')
    first,last=samples[0],samples[-1];delta=last['used_percent']-first['used_percent']
    elapsed=duration(calls['baseline']['started'],calls[last['key']]['ended'])/60
    count=len(events);hours=elapsed/60
    output+=['','## 吞吐与周额度','',f"7 天窗口：{first['used_percent']}% → {last['used_percent']}%，表面差值 {delta:+.3f} 个百分点。含心跳、冒烟、重试、暂停，其他会话和显示取整可能影响差值。",
             f"{count} 席，{elapsed:.2f} 分钟，峰值在途 {cert['peak']}；已报告 token 合计 {sum(receipt['usage']['total_tokens'] or 0 for receipt in calls.values()):,}。无 usage 的失败尝试不计入 token。"]
    if count and elapsed>0:
        output.append(f'实测 {count/elapsed:.2f} 席/分钟。')
    comparable=count and first['resets_at']==last['resets_at'] and delta>=0
    if comparable:output.append(f'每千席 {1000*delta/count:.3f} 个百分点。')
    output+=['','## 阶段 2 方案 B 估算','', '以 72 题共享两轮前缀，另 12 题重复全部十臂并复用原前缀：576 + 84 × 120 = 10,656 席；如重建这 12 题前缀为 10,752 席。若「12 重跑」仅指单臂，则为 9,360 席。未计为筛出 72 道未解题额外购买的前缀。']
    if count and elapsed>0 and suffix:
        for size in (10656,10752,9360):
            cost=f'{size*delta/count:.2f} 个百分点' if comparable and delta>0 else '不可辨识'
            output.append(f'- {size:,} 席：按合并吞吐线性折算 {size*hours/count:.2f} 小时，周额度消耗 {cost}。')
        minutes_a=duration(calls['baseline']['started'],calls['A20']['ended'])/60
        minutes_b=elapsed-minutes_a
        output.append(f'分阶段折算（首选）：前缀 {minutes_a:.2f} 分钟/160 席，后缀 {minutes_b:.2f} 分钟/{len(suffix)*72} 席；标准方案约 {(minutes_a*576/160+minutes_b*10080/(len(suffix)*72))/60:.2f} 小时。')
        if comparable:
            split=next(sample for sample in samples if sample['key']=='A20')['used_percent']
            output.append(f"分阶段周耗点估计 {(split-first['used_percent'])*576/160+(last['used_percent']-split)*10080/(len(suffix)*72):.2f} 个百分点；零读差不等于零消耗。")
    else:output.append('无完整六臂样本，不能据此前缀数据可靠估计十臂耗时或周耗。')
    if len(prefix)==20:
        ratio=len(plan['unsolved'])/20
        output.append(f'按本次前缀未解率粗估，120 题约留下 {120*ratio:.1f} 题（目标 72）；'+('有不足风险。' if ratio<.6 else '点估计足够，不能保证。'))
    output+=['','；'.join(advice) if advice else '没有足够证据调整题源配比。','保持主池冻结。校准样本小，六臂与十臂吞吐、额度不保证相同；估算不是实测承诺。']
    return '\n'.join(output)+'\n'

def audit(lean):
    require(read(STAGE)==preflight(),'protocol drift')
    require(STOP.exists() or (DATA/'complete.json').exists(),'incomplete: finish or resume before certification')
    calls={};identities={};points=[];samples=[];used=set();events=[];rounds=set();frozen=set()
    for folder in CALLS.iterdir():
        require(folder.is_dir() and not folder.is_symlink(),'unexpected call path')
        receipt=replay(folder);ident=read(folder/'request.json')['identity']
        require(not receipt['unknown'] and not receipt['tool_count'] and not suspicious(ident['prompt']),'event or disclosure')
        require(receipt['ended']>=receipt['started'],'clock')
        calls[folder.name]=receipt;identities[folder.name]=ident
        points.extend([(receipt['started'],1),(receipt['ended'],-1)])
    require(set(DATA.rglob('*.jsonl'))=={CALLS/name/'events.jsonl' for name in calls},'untracked JSONL')
    active=peak=0
    for _,change in sorted(points):
        active+=change;peak=max(peak,active);require(0<=active<=16,'concurrency')
    def check(name,text,meta):
        require(name not in used and identities[name]==dict(key=name,argv=argv(meta['kind']=='heartbeat'),meta=meta,prompt=text),'request reconstruction '+name)
        used.add(name);return calls[name]
    for name in sorted(calls,key=lambda name:calls[name]['started']):
        if identities[name]['meta']['kind']!='heartbeat':continue
        receipt=check(name,PING,dict(kind='heartbeat'))
        sample=read(BASE if name=='baseline' else DATA/'quota'/(name+'.json'))
        require(receipt['ok'] and receipt['text'].strip()=='OK' and session_sample(receipt)==sample,'live sample')
        samples.append(sample)
    require(samples and samples[0]['key']=='baseline','baseline missing')
    base=samples[0];last=samples[-1];reason=limit(base,last)
    require(all(not limit(base,sample) for sample in samples[:-1]),'past stop')
    if STOP.exists():
        stop=read(STOP);require(reason and stop['reason']==reason and stop['sample']==last and stop['baseline']==base,'invalid stop')
    else:require(not reason,'missed stop')
    if 'smoke' in calls:
        smoke=check('smoke',SMOKE,dict(kind='smoke'))
        require(smoke['started']>=calls['baseline']['ended'],'early smoke')
        lean.submit(lambda worker:smoke_ok(smoke,worker)).result()
    else:require(len(calls)==len(samples) and reason,'missing smoke')
    plan=None;previous=calls.get('smoke',calls['baseline'])['ended']
    checkpoint_names=[sample['key'] for sample in samples[1:] if not re.fullmatch('resume[0-9]+',sample['key'])]
    def lane(ident,arm,end,partial=False):
        priv,old,origin=initial(ident,arm,plan);board=[];history=[];start=previous
        for turn in ((1,2) if arm=='prefix' else (3,4,5)):
            checks=[];ends=[]
            for seat in SEATS:
                request=prompt_for(ident,arm,turn,seat,priv,old,board)
                require(not arm.startswith('off') or not request[1]['new_peers'],'peer leak')
                earliest=start
                for attempt in range(4):
                    name=f'{key(ident,arm,turn,seat)}-a{attempt}'
                    if partial and name not in calls:break
                    receipt=check(name,*request[:2])
                    require(earliest<=receipt['started']<=receipt['ended']<=end,'barrier order')
                    if receipt['ok']:break
                    require(receipt['retryable'],'unapproved retry');earliest=receipt['ended']
                if partial and (name not in calls or not receipt['ok']):continue
                require(receipt['ok'],'no valid response');ends.append(receipt['ended'])
                checks.append(lean.submit(process,ident,arm,turn,seat,request,receipt,priv,board))
            items=[future.result() for future in checks];path=rd(ident,arm,turn)
            if partial and not path.exists():
                events.extend(item[0] for item in items);return
            require(len(items)==4,'partial barrier')
            state=barrier(items,origin)
            require(read(path)==state,'independent verification mismatch '+path.name)
            rounds.add(path);events.extend(state['events']);history.append(state)
            priv,board=state['priv'],state['board'];start=max(ends)
        if arm=='prefix':
            if partial and not fr(ident).exists():return
            require(read(fr(ident))==freeze(ident,priv,board,history),'prefix snapshot drift');frozen.add(fr(ident))
    for label in checkpoint_names:
        index=len(frozen)//4 if not plan else 5+sum(1 for event in events if event['arm']!='prefix')//144
        expected,ids=list(checkpoints(plan))[index];require(expected==label,'checkpoint order')
        for ident in ids:
            for arm in (ARMS if plan else ['prefix']):lane(ident,arm,calls[label]['started'])
        previous=calls[label]['ended']
        if label=='A20':
            plan=select()
            if PLAN.exists():require(plan==read(PLAN),'selection drift')
    if reason and last['key'].startswith('resume') and used!=set(calls):
        _,ids=list(checkpoints(plan))[len(checkpoint_names)]
        for ident in ids:
            for arm in (ARMS if plan else ['prefix']):lane(ident,arm,calls[last['key']]['started'],partial=True)
    require(used==set(calls) and rounds==set(ROUNDS.glob('*.json')) and frozen==set(FROZEN.glob('*.json')),'unaccounted attempt, round or snapshot')
    if not reason:
        require(plan and read(PLAN)==plan and read(DATA/'complete.json')==dict(plan=sha(plan),last=last) and len(events)==160+72*len(plan['selected']),'incomplete plan')
    full=lemmas=0
    for event in events:
        for field in ('full','lemma'):
            result=event[field]
            if not result or not result['ok']:continue
            require(result['decl_sha']==QS[event['question']]['decl_sha'],'wrong target')
            if field=='full':
                require(result['exact_decl']==result['decl_sha'],'declaration drift');full+=1
            else:
                target=QS[event['question']]
                name=f"DtrLemma{event['round']}{event['seat']}"
                expected=sha(f"theorem {name} {target['binders']} : {event['lemma_goal']} := by")
                require(result['exact_decl']==expected,'lemma declaration drift');lemmas+=1
    cert=dict(ok=True,completed=not bool(reason),seats=len(events),peak=peak,full=full,lemmas=lemmas,tools=0,off_new_peers=0,detected_input_leaks=0,main_pool_requests=0,attempts=len(calls),weekly=samples,events_sha=sha(events),calls_sha=sha(calls),protocol_sha=sha(read(STAGE)),time=now())
    text=report(events,plan,samples,calls,cert)
    write(REPORT,text);put(CERT,dict(cert,report_sha=sha(text)))
    print('Certified',len(events),'seats;',full,'full;',lemmas,'lemmas;',REPORT.name)

def main():
    require(BASE.exists(),'no live baseline; no report')
    with exclusive(),LeanPool() as lean:
        try:audit(lean)
        except Exception as exc:
            put(CERT,dict(ok=False,error=type(exc).__name__,time=now()))
            write(REPORT,'# 未通过独立审计\n\n不得作为正式结果。\n');raise

if __name__=='__main__':main()
