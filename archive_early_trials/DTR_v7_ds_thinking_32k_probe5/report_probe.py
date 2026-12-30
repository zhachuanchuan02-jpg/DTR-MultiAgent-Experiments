from summary import *
a=stats(old,8192); b=stats(out,65536)
assert a==read(ROOT/'baseline.json')
put(ROOT/'measured.json',b)
for n in (32768,65536):
    p=ROOT/'limits'/f'{n}.reply'
    assert read(p)['http']==200 and read(p.with_suffix('.params'))==dict(PARAM,max_tokens=n)
assert len(list(out.glob('*/prefix/*.reply')))==40 and not list(ROOT.rglob('*.try*'))
lines=[]
add=lines.append
decision='PASS，值得排入 50 题深思档' if b['length']<4 else 'WARN，已用 65536，先复查截断席再决定是否扩跑' if b['length']<=12 else 'STOP，当前协议下长推理仍频繁截断，建议暂停扩跑'
add('# DeepSeek 开思考 · 五题同题前缀探针\n')
add(f"**{decision}。** 截断 {b['length']}/40（{b['length']/40:.1%}）。判据仅看截断率，低于 10% 为 PASS，10%–30% 为 WARN，高于 30% 为 STOP。\n")
add(f"模型 `{MODEL}`，thinking=enabled，temperature=0.2。32768、65536 各一次短请求均 HTTP 200，采用最高已测接受值 65536。两次试探不计入 40 席。")
add('同一题池、四席角色和提示模板。第一轮 20 个输入逐一相同，第二轮分别使用本次第一轮的核验结果与公卡。两轮均按四路 API 队列执行，每轮 20 席落盘后用一个 Lean 4.33.1 worker 顺序核验并释放。\n')
add('|指标|旧 8192|新 65536|\n|---|---:|---:|')
def row(label,fn):add('|'+label+'|'+'|'.join(fn(x) for x in (a,b))+'|')
for k,label in zip(('length','empty','action','proof'),('截断 finish=length','白卷 full_class=empty','has_action=True','提交非空 PROOF')):
    row(label,lambda x:f"{x[k]}/40 ({x[k]/40:.1%})")
for k,label in zip(('reason','body','total'),('平均推理 tokens（API 原值）','平均正文 tokens（估计）','平均总输出 tokens')):
    row(label,lambda x:f"{x[k]/40:,.2f}")
row('输出 p90 / 最大值',lambda x:f"{x['p90']:,} / {x['peak']:,}")
row('总输出 tokens',lambda x:f"{x['total']:,}")
for k in ('fact','tip'):row(k.upper()+' 覆盖题数 / 条数',lambda x:f"{x[k+'q']}/5 题，{x[k]} 条")
row('两轮内通过',lambda x:f"{x['solved']}/5 题")
row('平均每席 API 延迟',lambda x:f"{x['seconds']/40:.2f} 秒")
row('五题墙钟跨度',lambda x:f"{x['wall']:.1f} 秒")
add('\n每题 8 席，以下均为旧 → 新。\n\n|题号|截断|白卷|动作|PROOF|FACT|TIP|通过|输出 tokens|\n|---|---:|---:|---:|---:|---:|---:|---:|---:|')
for y,z in zip(a['detail'],b['detail']):
    add('|'+y['id']+'|'+'|'.join(f'{int(y[k]):,} → {int(z[k]):,}' for k in ('length','empty','action','proof','fact','tip','solved','total'))+'|')
add(f"""
has_action 包含 FACT、JUSTIFY、PROOF 任一非空。FACT 与 TIP 采用原快照内按题去重的已证引理和筛选后提示，TIP 未经证明。通过指至少一席目标证明核验成功。

API 推理计数超过总输出的旧、新席数分别为 {a['overflow']}、{b['overflow']}。正文为空记 0，其余取总输出减推理并在 0 截底。总输出按 completion_tokens，p90 取升序第 36 席。旧墙钟用最早回包文件修改时间减相应延迟（逐席回推后取最早）至最后快照估算，旧任务共享 16 路队列并穿插其他题。新墙钟用本次起止记录，包含两批核验。两者调度不同。

## 50 题四臂预算

T0、T5、T6_fact_only、T6_fact_off 共享两轮前缀，后缀各跑第 3–5 轮。无补题、重试时共 50 × (2 × 4 + 4 × 3 × 4) = **2,800 次**，含前缀 400 次和后缀 2,400 次。

按五题均值估算 **{70*b['total']:,} 输出 tokens，约 {70*b['wall']/3600:.1f} 小时**（四路、相同分批效率）。仅按四路满载 API 估算为 {70*b['seconds']/14400:.1f} 小时。若只保留前缀未解题，每额外筛一题增加 8 次调用。五道指定难题无法代表全池，后缀与补题开销未经实测。""")
s='\n'.join(lines)+'\n'
write(ROOT/'report.md',s)
dest=Path('/tmp/dtr_v7_ds_thinking_32k_probe5_report.md')
assert not dest.is_symlink() and (not dest.exists() or dest.read_text() in ('',s))
dest.write_text(s)
assert dest.read_text()==s
print(s)
