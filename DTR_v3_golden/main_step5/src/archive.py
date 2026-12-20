"""Human index, local quality checks, and a complete portable digest list. Does not open other pools."""
from common import *
from report import ts,num,pct
from isolation import check_old
def digest(file):
    with file.open('rb') as f:
        h=hashlib.sha256()
        while b:=f.read(2**20):h.update(b)
        return h.hexdigest()
def docs():
    q=read(ROOT/'MAIN_STEP5_CLOSED')
    require(q['status']=='MAIN_STEP5_CLOSED','close first')
    require(not q['stage3_authorized'],'unwanted activation')
    for name,h in q['checks'].items():require(digest(ANA/name)==h and read(ANA/name)['status']=='PASS','audit changed')
    deny=read(ANA/'NetworkDenial.json');require(deny['network_calls']==deny['credential_access']==0 and deny['closed']==digest(ROOT/'MAIN_STEP5_CLOSED'),'tripwire')
    verify=read(ANA/'DualStatistics.json');t=verify['main'];assert verify['differences']==0
    bill=read(ANA/'BillingAudit.json')['A'];co=bill['counts'];cash=bill['cash']
    n=t['n'];r=t['repeat_n'];k=read(ANA/'MainStep5Audit.json')
    progress=rows(LOG/'progress.jsonl')
    require(any(u['prefix']==320 for u in progress),'prefix checkpoint')
    for j in range(25,n+1,25):require(any(u['done']>=j and u['done']<=j+2 for u in progress),'missing checkpoint '+str(j))
    require(co['successes']==2560+120*(n+r) and deny['attempts']==co['successes']+co['local_failures'],'quota error')
    require(digest(DATA/'plan.json')==q['plan']==(DATA/'plan.sha256').read_text().split()[0],'ledger plan')
    require(digest(DATA/'selection.json')==q['selection'],'selection')
    for name,h in read(DATA/'plan.json')['body']['sources'].items():require(digest(ROOT/name)==h,'sealed code changed')
    require(digest(LOG/'main.sqlite')==q['settlement']['ledger'] and digest(LOG/'cost.jsonl')==q['settlement']['meters'],'settlement hash')
    require(check_old()=={'DTR_v3_golden':111,'probe_run':333},'legacy boundary')
    require(read(ROOT/'control/checked.json')['differences']==0 and read(ROOT/'control/prior.json')['authorization']=='PENDING','Stage 3 plan')
    (ROOT/'PROGRESS.md').write_text(f"""# DTR v3 主实验进度

**MAIN_STEP5_CLOSED**　北京时间 {ts(q['utc'])}，推理已关闭，四层复核完成。

- 主池 320/320 题完成两轮四席前缀，{len(selection()['unsolved'])} 题未解。
- {n}/{n} 题首次十档完成，十档全败 {t['distribution'][0]} 题，占 {pct(t['distribution'][0]/n)}。重复十档完整完成 {r}/{r} 题。
- 有效响应 {num(co['successes'])} 条，首发和重试合计 {num(deny['attempts'])} 次。总用量 {co['token_totals'][-1]/1e6:.6f} 百万 token。
- 账户高水位增加 {cash['all_increment']} 元，其中本阶段归属已扣 {cash['billed']} 元。账面余额 {cash['balance']} 元。
- 首胜轮回放、重复复核及逐笔计量见[主报告](../MAIN_STEP5_REPORT.md)。历史检查点在 [progress.jsonl](logs/progress.jsonl)。
- 主实验剩余时间为 0。后续 80 题仍封存，模型调用 0 次。等待独立审批。
""")
    (ROOT/'README.md').write_text(f"""# DTR v3 主实验本地索引

[主报告](../MAIN_STEP5_REPORT.md)　·　[Stage 3 规则](../STAGE3_PRIOR_PLAN.md)　·　[四层复核摘要](MAIN_STEP5_CLOSED)　·　[进度与结账](PROGRESS.md)

本目录已关闸。这里只保存主池实验及其复核证据，含原始模型请求与回答，宜本地审阅。无需任何凭证即可核对文件和计算结果。已封存账本不打开写模式。当前没有后续阶段的推理授权。

## 从一题追到一笔账

1. 从 [questions.csv](analysis/questions.csv) 选主池编号。用 [selection.json](data/selection.json) 查冻结摘要、席对和顺序。单臂明细在 [arms.csv](analysis/arms.csv)，首轮以 on 或 off 开头，重跑另带 rep_。prefix 指公共前缀。
2. 按 p、arm、round 读 [rounds.csv](analysis/rounds.csv)。逐笔表 [calls.csv](analysis/calls.csv) 使用 r 和 seat，id 连接只读账本 logs/main.sqlite 的 seats 和 usage。每条失败尝试有单独的 id，未返回用量时留空，分摊为零。[retries.csv](analysis/retries.csv) 保存未成功的原尝试，补发可按相同题、臂、轮、席追溯。
3. 请求重建索引在 audit/request_replay.jsonl。data/frozen 存每题冻结状态，data/rounds 和 data/blocks 存每轮与每臂证据。所有哈希使用 SHA-256。主池输入清单中的 type_hash 是 Lean 表达式指纹，独立重验还检查内核定义等价。
4. [计费窗口](analysis/windows.csv) 连接累计现金与按完成时间排序的回执，first、last 为从 1 开始的闭区间。分摊见 cash_cny，accrued_cny 加入估算尾款。后缀单独和加回一次前缀的情景在 [resource_views.csv](analysis/resource_views.csv)。cl100k_input 与 cl100k_output 仅对可见文本分词。
5. [独立重验证书](audit/certified.jsonl) 每条对应一个核验通过的整题或引理。tag 依次给出题号、实验臂、轮与席、证明种类。洁净重编覆盖 {num(k['claims'])} 份。失败分层及复检记录在 audit/failure_strata.json 和 audit/failure_recheck.json。

## 从结论追到计算

|项目|材料|
|---|---|
|事前锁定|[协议](PROTOCOL.md)、[计划](data/plan.json)、[离线夹具](evidence/offline_tests.json)、[限流与预算测试](evidence/guard_tests.json)|
|一　请求与隔离|[输入审计](analysis/InputIsolation.json)、src/replay.py、src/isolation.py|
|二　执行与账单|[账单](analysis/BillingAudit.json)、[并发](analysis/Traffic.json)、[资源](analysis/Resources.json)、src/money.py、src/billing_b.py|
|三　Lean 4.33.1|[独立重验](analysis/MainStep5Audit.json)、lean_env/CertifyNamed.lean、audit/kernel、src/negative.py|
|四　统计|[双路核对](analysis/DualStatistics.json)、audit/statsA.json、audit/statsB.json、audit/knowledgeA.json、audit/knowledgeB.json|
|控制开发|[拟合约束](control/DECISIONS.md)、[模型](control/policy.json)、[交叉验证](control/validation.json)、[空白位置与行动表](control/prior.json)|
|关闸|[停发](DISPATCH_STOPPED)、[关闸](MAIN_STEP5_CLOSED)、[断网测试](analysis/NetworkDenial.json)|

统计路径 A 从事件与分摊表汇总，路径 B 从 SQLite 及洁净证书重算。共同输入包括锁定题序、固定的三类用量权重、知识分组与单步阴性检查。两路各自重建计费窗口与逐笔分摊。交互重抽在 A 用索引，在 B 用整题重数。判据与实现见 src/stats_a.py、src/stats_b.py、src/knowledge.py、src/knowledge_b.py、src/dual.py。

## 22,214 席暂停点与最终交接

[恢复范围检查](analysis/RestorationAudit.json)核对旧回执和[506 席映射](analysis/restored_seats.csv)。[补充终验](analysis/CloseoutCheck.json)逐项检查正式停发后的 Lean 进程、独立证书、主检验及等 token 截断。旧阶段报告和索引在 checkpoint_22214 下。外部中断时的独立只读账本和写入日志在 checkpoint_22390，实际已成功 22,390 席。[末次补齐清单](analysis/last_330.csv)逐行对应剩余 330 席。第一个暂停点的原始目录布局已保存在 checkpoint_22214/pre_resume/main_step5，进入该目录后可用原命令独立复验 8,143 项。历史副本只用于核查，请勿在副本启动推理。正式结论以上面的主报告和四层终验为准。

## 完整性检查

在 main_step5 下执行 `shasum -a 256 -c SHA256SUMS`。清单包括两份上级报告、代码、锁定数据、账本、审计、图件和最终文档。中期备份、阶段报告和索引一并纳入。Lean 入口指向本目录内的 runtime_mount/project/main/lean_env。原先只读借用的库路径已失效，未对旧目录做写入。已将 8,690 个本地包和 34,760 个实际编译依赖分别编目。要复核模块本身，在此目录执行 `shasum -a 256 -c evidence/runtime_modules.sha256`。缓存、连接锁、临时目录和最终索引自身不纳入清单。旧封存仅检查元数据，不读取其参考证明和留出内容。
""")
    for p in [V3/'STAGE3_PRIOR_PLAN.md',V3/'MAIN_STEP5_REPORT.md',ROOT/'PROGRESS.md',ROOT/'README.md']:
        body=p.read_text()
        require('NaN' not in body and 'None' not in body and 'TODO' not in body and '\ufffd' not in body,'unfilled report '+p.name)
        for dst in re.findall(r'\]\(([^)]+)\)',body):
            if ' ' in dst or dst.startswith('4,'):continue
            if '/' in dst or '.' in dst:require((p.parent/dst).is_file(),'link '+dst)
    for stem in ['01_dose','02_tokens','03_mechanisms','04_repeats']:
        for suf,magic in [('png',b'\x89PNG'),('pdf',b'%PDF')]:
            a=FIG/(stem+'.'+suf)
            require(a.stat().st_size>13000 and a.read_bytes().startswith(magic),'bad plot')
def archive():
    docs()
    files=[V3/'MAIN_STEP5_REPORT.md',V3/'STAGE3_PRIOR_PLAN.md']
    for root in ('data','evidence','lean_env','control','analysis','audit','figures','logs','src','checkpoint_22214','checkpoint_22390'):
        for path in (ROOT/root).rglob('*'):
            if path.is_symlink() or not path.is_file() or path.suffix in ('.lock','.tmp','.pyc') or 'home' in path.parts or 'tmp' in path.parts:continue
            require(not path.name.endswith(('-wal','-shm')),'SQLite uncheckpointed')
            require(not path.name.startswith('.env') and path.name!='auth.json','restricted content')
            files.append(path)
    files+=[ROOT/v for v in ('py','DISPATCH_STOPPED','MAIN_STEP5_CLOSED','PROGRESS.md','PROTOCOL.md','README.md')]
    require(len(files)==len(set(files)),'duplicate manifest entry')
    require(digest(EV/'runtime_modules.sha256')==read(EV/'runtime_inventory.json')['sha256'],'compiled module digests')
    require(read(ANA/'CloseoutCheck.json')['gate_sha256']==digest(ROOT/'MAIN_STEP5_CLOSED'),'closeout record')
    lines=[digest(f)+'  '+os.path.relpath(f,ROOT) for f in sorted(files)]
    path=ROOT/'SHA256SUMS';path.write_text('\n'.join(lines)+'\n')
    found=0
    pattern=re.compile(rb'(?i)(?:\bsk-[A-Za-z0-9_-]{22,}|\bbearer[ \t]+[A-Za-z0-9_.-]{18,}|STEP_THESIS_API_KEY\s*=\s*[\"\x27]?[A-Za-z0-9_-]{12,})')
    for p in files:
        if p.suffix not in ('.txt','.json','.jsonl','.sqlite','.csv','.md','.log','.py'):continue
        with p.open('rb') as stream:
            cap=b''
            while buf:=stream.read(1024*1024):
                x=cap+buf
                if pattern.search(x):found+=1;break
                cap=x[-200:]
    print('credential-pattern hits',found,'indexed',len(files),'files',digest(path))
    require(not found,'inspect redaction')
    signal('indexed',len(lines),'files SHA-256',digest(path))
if __name__=='__main__':archive()
