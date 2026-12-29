#!/usr/bin/env python3
"""Certified-only publication. Consumes aligned tables, never private solver or reference sources."""
from common import *
from charts import charts,pct
from vector import Quartz
import base64,csv,io,xml.etree.ElementTree as XML

def aligned(s,plan_id):
    # Read the small certificate and aligned tables. Never reopen raw responses to draw.
    name='audit/synthetic_final.json' if s.synthetic else 'audit/independent_certification.json'
    x=check_sha(s.get(name),'publication certificate')
    require(x['synthetic']==s.synthetic and x['ok'] and x['completed'] and not x['partial'] and
        x['scope']=='final' and x['plan']==plan_id and x['seats']==8*x['screened']+10080,'final certificate required')
    require(set(x['layers'])=={'L1','L2','L3','L4'},'four layers required')
    for label,meta in x['layers'].items():
        require(sha(s.raw(meta['file']))==meta['sha']==x['files'][meta['file']],'certificate layer '+label)
        report=s.get(meta['file'])
        require(report['ok'] and report['evidence_sha']==x['evidence_sha'] and report['anomalies']==0,'failed '+label)
    require(report['scope']=='final','wrong scope')
    diff=s.get(x['layers']['L4']['file'])
    require(diff['difference_rows']==0 and diff['bootstrap_A']==diff['bootstrap_B'] and diff['table_sha_A']==diff['table_sha_B']==x['table_sha'],'unaligned statistics')
    tables=[]
    for key in ('A','B'):
        path=x['path']+'/'+key+'_tables.json'
        require(sha(s.raw(path))==x['files'][path],'table bytes')
        tables.append(s.get(path))
    require(tables[0]==tables[1] and sha(tables[0])==x['table_sha'] and
        tables[0]['screen']['N']==72 and tables[0]['repeat']['n']==12,'aligned population')
    return x,tables[0]

def report(t,cert,index):
    s=t['screen'];h=t['histogram'];r=t['repeat'];ops=t['operations']
    flag='SYNTHETIC · 仅用于离线验收 · ' if cert['synthetic'] else ''
    out=[f'# {flag}DTR v4 阶段 2 方案 B','']
    if flag:out+=['**本页全部数值均由合成夹具生成。没有真实模型调用，不作实验结论。**','']
    out+=['## 设计与样本流','',
        f"计划 A 的对象 SHA-256 为 {cert['plan']}。统计索引摘要为 {t['bootstrap_sha']}。",
        '固定 gpt-6.3-astra，推理强度 low。四席两轮前缀筛题，每个后缀臂三轮四席。每道题共享一份原前缀，通信只增加紧邻上轮的同伴卡。全清仍保留旧公共板。',
        f"{sum(s['candidate'].values())} 道候选实筛 {s['S']} 道，前缀解出 {s['solved']} 道，入组 72 道。跨域替补 {s['deviations']} 道。每对半清 12 题，另取 12 个完整十臂重测块。",
        f"主块中全败 {h[0]} 题，分歧 {sum(h[1:-1])} 题，全解 {h[10]} 题。",'',
        '## 固定机会与确认性检验','',
        '|臂|整题通过/72|解题率|95% 区间|第 3、4、5 轮累计题数|','|---|---:|---:|---:|---:|']
    for arm in ARMS:
        row=t['arms'][arm]
        out.append(f"|{arm}|{row['wins']}/72|{pct(row['rate'])}|{' 至 '.join(map(pct,row['ci']))}|{' / '.join(map(str,row['cumulative']))}|")
    out+=['','整题配对单侧精确 McNemar 以 on2 独胜为救回，对照独胜为丢失。']
    for name in ('on2-on0','on2-on4'):
        row=t['pairs'][name]
        out.append(f"{name} 救回 {row['b']} 题、丢失 {row['d']} 题，差值 {pct(row['effect'])}，95% 区间 {' 至 '.join(map(pct,row['ci']))}，p = {float(row['p']):.8g}。")
    out+=[f"交并检验 p = {float(t['iut']['p']):.8g}。"+('两个方向均为正且通过单侧 0.05 门槛，比较范围限于两个端点。' if t['iut']['passed'] else '联合优越性未通过预定门槛，不能据此认定等效。'),
          '','## 通信交互','',
          '按实际领域对整题十维向量分层有放回重抽 20,000 次。95% 区间为未校正的 nearest-rank 百分位区间。Γ 为中间档通信差减端点通信差。双侧中心化重抽为近似检验，六项一起做 Holm 校正。',
          '','|Γ|估计|95% 区间|原始 p|Holm p|退化|','|---|---:|---|---:|---:|---|']
    for key,row in sorted(t['gamma'].items()):
        out.append(f"|{key}|{pct(row['estimate'])}|{' 至 '.join(map(pct,row['ci']))}|{float(row['p']):.6g}|{float(row['adjusted']):.6g}|{'是' if row['degenerate'] else '否'}|")
    out+=['','## 原池与补池敏感性（探索性）','',
          '补池是在观察原池筛选缺口后追加的。以下分层仅描述组内差异，不能据此认定两批题的难度可比。','',
          '|批次|实筛|入组|on2 − on0|on2 − on4|','|---|---:|---:|---:|---:|']
    for cohort,count in sorted(s['cohorts'].items()):
        group=t['sensitivity'].get('cohort/'+cohort)
        values=[pct(v) for v in group['primary']] if group else ['NA','NA']
        out.append(f"|{cohort}|{count}|{group['n'] if group else 0}|{values[0]}|{values[1]}|")
    out+=['','## 部署与资源账','',
        '费用按后缀增量、单臂部署和实际项目三种路径分别列示。每十万 token 效率以总胜题数除以总成本计算，包含失败席。首胜轮即停计该轮四个席，串行口径仅供乐观参照。',
        '','|臂|后缀每十万 total 解题数|后缀每十万 output 解题数|首胜轮停节省 total|含前缀节省 total|','|---|---:|---:|---:|---:|']
    for arm in ARMS:
        e=t['efficiency'][arm+'/suffix']
        savings=[pct(t['savings'][arm+'/'+x]['round']['save_total_tokens']) for x in ('suffix','deployment')]
        out.append(f"|{arm}|{float(e['total']['per100k']):.4f}|{float(e['output']['per100k']):.4f}|{savings[0]}|{savings[1]}|")
    out+=['','事后删失只评估已观察轨迹的预算可用性。分档结果、四席整轮计费和在途敏感性见对齐底表。','',
        '|项目|次数|已知 total token|未知用量次数|','|---|---:|---:|---:|']
    for name in ['formal','extra','auxiliary','physical']:
        b=ops['books'][name]
        out.append(f"|{name}|{b.get('attempts',0)}|{b.get('total_tokens','NA')}|{b.get('unknown',0)}|")
    windows={}
    for stamp,reset,used,base,mode,wave,reason,count in ops['samples']:
        windows[reset]=(mode,base,used)
    out.append('')
    for window,(mode,base,last) in windows.items():
        out.append(f"{mode} 窗口至 {iso(window,CN)}，观测 {base}% 至 {last}%，净增 {float(last)-float(base):.3f} 个百分点。")
    out+=['账户读数含并行活动及显示取整误差。缓存与推理 token 是输入和输出的子集。','',
        '## 探索性机制与重复性','',
        '未重置席与同题同席 k = 0 配对，先题内平均，再题间平均。轮 3 为无新增通信的负对照。']
    for k in (1,2,3):
        z=t['spill'][f'{k}/kept/all']
        out.append(f"k = {k} 未重置席三轮通过差为 on {pct(z['on'])}、off {pct(z['off'])}，两者之差 {pct(z['contrast'])}。")
    out+=[f"知识结构检查共记 {sum(z['visible'] for z in t['knowledge'].values())} 次可见机会，违规 {sum(z['violations'] for z in t['knowledge'].values())} 次。依赖闭包、词面引用、正规化重推和策略延续分列，均不解释为隐式思维或因果机制。",
        f"12 道重测题中十位向量完全一致率 {pct(r['complete_match'])}，120 对总体翻转率 {pct(r['all_flip'])}，按题重抽的 95% 区间 {' 至 '.join(map(pct,r['flip_ci']))}。",
        '重测与主测使用同一原前缀，不能估计重新筛题的稳定性。分波比较同时受到题目、缓存及跨周环境影响。','',
        '## 独立审计与边界','',
        f"四层检查均已通过。独立复核整题 {cert['rechecks'].get('full',0)} 项、FACT {cert['rechecks'].get('lemma',0)} 项。L4 固定十二位 half-even 比较差异行数为 0。",
        f"截断未知 {ops['truncation'].get('None',0)} 席。停止记录 {len(cert['stop_records'])} 条，批准的跨窗例外 {len(cert['exceptions'])} 条。",
        '输入按白名单重建并核查来源名、别名和年份。没有完整主池参考解片段指纹，未检测到泄漏不能排除训练期接触。主检验仅针对所选未解题与两个预定端点。阶段 3 未启动。','',
        '## 图表','']
    for name,title in index:
        out.append(f'- [{title}](figures/{name}.pdf) · [底表](figures/{name}.csv) · [预览](figures/{name}.png)')
    return '\n'.join(out)+'\n'

def verify_archive(s):
    included=set()
    for line in s.raw('SHA256SUMS').decode().splitlines():
        digest,rel=line.split('  ',1)
        require(rel not in included and rel!='SHA256SUMS' and sha(s.raw(rel))==digest,'archive drift '+rel)
        included.add(rel)
    require({'STAGE2_REPORT.md','results/aligned.json'}<=included and
        len([x for x in included if x.endswith('.pdf')])==15,'archive incomplete')
    return included

def publish(s,plan_id):
    cert,tables=aligned(s,plan_id)
    if s.has('SHA256SUMS'):
        verify_archive(s)
        return
    require(sha(tables)==cert['table_sha'],'unsealed tables')
    s.put('results/aligned.json',tables)
    files=['results/aligned.json']
    renderer=Quartz()
    index=[]
    for scene in charts(tables,s.synthetic):
        stem='figures/'+scene.tag
        svg=scene.svg()
        XML.fromstring(svg)
        # Quartz uses random font subset tags and creation metadata. Pin the original bytes
        # before publication so an interrupted export can resume without replacing them.
        staged='state/publication/'+scene.tag+'.json'
        if not s.has(staged):
            pdf=renderer.pdf(scene)
            s.put(staged,sealed(dict(table=cert['table_sha'],svg=sha(svg),pdf=base64.b64encode(pdf).decode())))
        cache=check_sha(s.get(staged),scene.tag)
        require(cache['table']==cert['table_sha'] and cache['svg']==sha(svg),'unrelated figure checkpoint')
        pdf=base64.b64decode(cache['pdf'],validate=True)
        outputs={'svg':svg,'pdf':pdf,'png':renderer.png(scene),'csv':scene.csv(),
            'md':'# '+('SYNTHETIC · ' if s.synthetic else '')+scene.title+'\n\n'+scene.subtitle+'\n\n'+scene.caption+'\n'}
        for ext,content in outputs.items():
            rel=stem+'.'+ext
            s.write(rel,content)
            files.append(rel)
        index.append((scene.tag,scene.title))
    require(len(index)==15,'figure count')
    for source in ('charts.py','vector.py','plot_stage2.py'):
        s.write('figures/source/'+source,(BASE/source).read_bytes())
        files.append('figures/source/'+source)
    s.write('STAGE2_REPORT.md',report(tables,cert,index))
    files.append('STAGE2_REPORT.md')
    if not s.synthetic:
        lock=check_sha(s.get('locks/A.json'),'A')
        from prepare import code_hashes
        files+=list(code_hashes())+s.files('locks/*')+['config/blind_index.json',
            'audit/independent_certification.json']+list(cert['files'])+s.files('audit/L*.json')
        if s.has('locks/A.expansion-v1.json'):
            files+=['expansion/'+n for n in ('expansion_pool.jsonl','manifest.csv','provenance_private.jsonl','baseline_records.json','screening.json','SHA256SUMS','activation.json')]
        if s.has('audit/wave1_certification.json'):files.append('audit/wave1_certification.json')
    else:
        files+=['audit/synthetic_final.json']
    s.write('SHA256SUMS',''.join(f'{sha(s.raw(path))}  {path}\n' for path in sorted(set(files))))
    verify_archive(s)

def main():
    ap=Parser(description='Certified final figures only',allow_abbrev=False)
    ap.add_argument('--certified-only',action='store_true',required=True)
    ap.add_argument('--finalize-report',action='store_true',required=True)
    ap.parse_args()
    s=Store()
    with s.lock():
        os.environ['HOME']=str(BASE/'lean_env/home')
        from prepare import load_plan,verified_code,amendment_sha
        plan,_=load_plan(s)
        cert=check_sha(s.get('audit/independent_certification.json'),'final')
        require(cert['source_sha']==sha(verified_code(s,plan)) and
                cert.get('amendment_sha')==amendment_sha(s),
                'certified source drift')
        for label in ('B','C'):
            data=s.get('locks/'+label+'.json')
            check_sha(data,label)
            require(data['sha']==cert[label],'changed milestone')
        publish(s,plan_id(plan))
        print('Certified tables, 15 vector figures, report and SHA256SUMS verified.')

if __name__=='__main__':sys.exit(command(main))
