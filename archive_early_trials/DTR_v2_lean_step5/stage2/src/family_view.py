"""Generate a self-contained, script-free family matrix from paired CLI and event outcomes."""
from prior import guard
from tables import *
from html import escape as esc
from html.parser import HTMLParser
from collections import Counter
A=ROOT/'analysis';D=ROOT/'data'
arms='on0 on1 on2 on3 on4 off0 off2 off4'.split()
head='''<!doctype html><html lang="zh-CN"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'; form-action 'none'">
<title>36 题配对重放 | DTR 2</title><style>
*{box-sizing:border-box}body{font:15px/1.58 -apple-system,BlinkMacSystemFont,"PingFang SC","Microsoft YaHei",sans-serif;background:#f5f8fa;color:#142e45;margin:0}main{max-width:1160px;margin:0 auto;padding:38px 22px 96px}header{display:flex;justify-content:space-between;align-items:baseline;flex-wrap:wrap}h1{letter-spacing:-.7px;line-height:1.3;font-size:clamp(24px,4vw,36px);margin:12px 0 0}small{color:#476076}b{font-weight:620}p{margin:9px 0 18px}.over{color:#087868;font:700 12px/1.4 -apple-system,sans-serif;letter-spacing:1px}
input{width:1px;position:absolute;opacity:0}label{display:inline-flex;align-items:center;border:1px solid #cfdae2;background:white;margin:0 5px 6px 0;padding:6px 14px;border-radius:8px;cursor:pointer}input:checked+label{border-color:#142e45;color:white;background:#142e45}input:focus-visible+label,summary:focus-visible{outline:3px solid #d4851e}input#rescue:checked~section details:not(.rescue),input#loss:checked~section details:not(.loss),input#rep:checked~section details:not(.rep),input#flip:checked~section details:not(.flip),input#diff:checked~section details:not(.diff),input#strict:checked~section details:not(.strict){display:none}
section{margin-top:15px}.grid{display:grid;grid-template-columns:minmax(210px,1fr) repeat(8,59px);gap:5px;align-items:center}.grid>b{text-align:center;font-size:13px;line-height:1.55;font-variant-numeric:tabular-nums}.top{background:#e5edf2;border-radius:9px;position:sticky;top:0;z-index:2;padding:11px 14px}.top>b:nth-child(n+7){color:#155f91}.sub{padding:8px 14px;color:#456070}
summary{padding:8px 14px;cursor:pointer;list-style:none}summary::-webkit-details-marker{display:none}summary:hover{background:#edf6f7}details{border-bottom:1px solid #dce6ec;background:white}details[open]{margin:5px 0;border:1px solid #aac2d2;border-radius:7px}summary .id::before{content:"＋";color:#548098;margin-right:9px}details[open] summary .id::before{content:"－"}summary .id{font-size:13px;font-variant-numeric:tabular-nums;font-weight:650;display:inline-block;min-width:85px}.ok,.off,.no,.changed{border-radius:4px;display:block;padding:4px 0;color:white;font-size:15px}.no{background:#edf1f4;color:#687e90}.off{background:#186eaa}.ok{background:#087868}.changed{outline:2px solid #d2781a;outline-offset:-2px}
article{padding:0 17px 16px}article p{margin:8px 0}code{font:13px/1.65 ui-monospace,Menlo,monospace;white-space:pre-wrap;overflow-wrap:anywhere}pre{padding:10px 14px;border-radius:7px;background:#f5f8fa;white-space:pre-wrap}.note{color:#8c4716;font-weight:600;font-size:13px;margin-left:8px}.lane{padding:0 0 8px}.lane div{color:#526f81}.lane>b{font-size:12px}footer{font-size:13px;margin-top:24px;color:#476076}
@media(max-width:880px){main{padding:22px 10px 65px}.grid{grid-template-columns:repeat(8,minmax(0,1fr));gap:3px}.grid>div{grid-column:1/-1}.grid>b{font-size:11px}.top,.sub,summary{padding:9px 7px}article{padding:0 7px 10px}.id{min-width:76px!important}label{font-size:13px;padding:5px 9px}small{font-size:11px}.top>div{display:none}}
</style><main><div class="over">DTR 2　/　LEAN 4　 ·　 STAGE 2 CLOSED</div>
<header><h1>36 道未解题的八臂重放</h1><small>4 席 × 3 轮　·　12 个重复块单列</small></header>
<p>每格代表一个实跑团队。✓ 表示至少一席通过整题验证，— 表示未解。展开题目可查原声明、重置次序、首解席和重复结果。橙框标出重采翻转。</p>'''
def assemble():
    guard()
    pool={x['id']:x for x in read(D/'pool.json')};sel=read(D/'selected.json')
    runs=read(A/'receipt_score.json')['runs']
    event=read(A/'event_score.json')['runs'];assert event==runs
    rr={(r['q'],r['arm']):r for r in runs}
    roles=['','结构','代数','构造','替代']
    desc={'alg':'代数与不等式','dis':'组合与离散','fun':'函数与分析','num':'数论'}
    strict={g['id']for g in read(D/'groups.json') if g['strict']}
    cells=[];filters=Counter()
    def marks(q,prefix):
        out=''
        for a in arms:
            success=rr[q,prefix+a]['solved'];changed=bool(prefix and success!=rr[q,a]['solved'])
            col=('no'if not success else 'off'if a.startswith('off')else 'ok')+(' changed'if changed else'')
            out+='<b class="'+col+'" aria-label="'+('已解'if success else'未解')+'">'+('✓'if success else'—')+'</b>'
        return out
    winners=table(A/'first_solves.csv')
    costs={(t['q'],t['arm']):t['amount_cny']for t in table(A/'cost_by_arm.csv')}
    for s in sel:
        q=s['id'];u=pool[q]
        def val(a):return rr[q,a]['solved']
        rep=(q,'ron0')in rr
        flags=['all']
        if val('on2')>max(val('on0'),val('on4')):flags.append('rescue')
        if val('on2')<max(val('on0'),val('on4')):flags.append('loss')
        if rep:flags.append('rep')
        if rep and any(val('r'+a)!=val(a)for a in arms):flags.append('flip')
        if val('on2')!=val('off2'):flags.append('diff')
        if q in strict:flags.append('strict')
        filters.update(flags)
        tag=' · '.join(w for k,w in [('rescue','救回'),('loss','丢失'),('rep','重采'),('strict','严格引理')]if k in flags)
        cells.append(f'<details class="{" ".join(flags)}"><summary class="grid"><div><span class="id">{q}</span>{esc(u["family"])}<span class="note">{tag}</span></div>'+marks(q,'')+'</summary><article>')
        cells.append('<p><b>'+esc(desc[u['domain']])+'　/　'+esc(u['stratum'])+'</b>　'+('FormalMATH'if q[0]=='F' else'miniF2F Valid')+'　'+esc(u['src_name'])+'</p>')
        cells.append('<pre><code>'+esc('theorem DtrGoal '+u['binders']+' : '+u['goal'])+'</code></pre>')
        cells.append('<p>重置次序　'+' → '.join(f'{j} 席（{roles[s["roles"][j-1]]}）'for j in s['mask_order'])+'。各臂取前 k 席。</p>')
        for pf in (['','r']if rep else ['']):
            description='重采'if pf else '首次'
            if pf:cells.append('<div class="grid lane"><div>重采结果</div>'+marks(q,pf)+'</div>')
            first=[]
            for a in arms:
                proof=[f for f in winners if f['q']==q and f['arm']==pf+a]
                first.append('—'if not proof else 'R'+str(proof[0]['round'])+' / '+','.join(v['seat']for v in proof))
                assert int(bool(proof))==val(pf+a)
            cells.append('<div class="grid lane"><div>'+description+'首解轮次 / 席号</div>'+''.join('<b>'+v+'</b>'for v in first)+'</div>')
            cells.append('<div class="grid lane"><div>'+description+'臂费用估算（元）</div>'+''.join(f'<b>{float(costs[q,pf+a]):.3f}</b>'for a in arms)+'</div>')
        cells.append('<small>声明 SHA-256</small>　<code>'+u['decl_sha']+'</code></article></details>')
    selectors=''.join(f'<input type="radio" name="view" id="{k}"'+(' checked' if k=='all' else '')+f'><label for="{k}">{v}　{filters[k]}</label>' for k,v in [('all','全部'),('rescue','开通信半清救回'),('loss','开通信半清丢失'),('diff','半清开关结果不同'),('strict','严格私有引理'),('rep','重复块'),('flip','有翻转')])
    top='<section><div class="grid top"><div><b>题族</b>　<small>通信状态 / 重置席数</small></div>'+''.join('<b>'+('开'if a.startswith('on')else'关')+' / '+a[-1]+'</b>'for a in arms)+'</div>'
    top+='<div class="grid sub"><div>全体首次解出数（筛选不改变分母）</div>'+''.join('<b>'+str(sum(rr[s['id'],a]['solved']for s in sel))+'/36</b>'for a in arms)+'</div>'
    bottom='''</section><footer>救回要求两端均失败而半清成功。丢失要求至少一端成功而半清失败。费用按实扣窗口分摊，末次请求包含估计值。筛选供查阅个案，不重做推断。此页面不访问网络。</footer></main></html>'''
    html=head+selectors+top+''.join(cells)+bottom
    assert filters=={'all':36,'rescue':2,'loss':2,'rep':12,'flip':4,'strict':3,'diff':4}
    assert html.count('class="grid lane"')==108 and html.count('<details')==36 and html.count('aria-label=')==384
    assert '<script'not in html and 'http:'not in html and 'https:'not in html
    parser=HTMLParser();parser.feed(html);parser.close()
    (ROOT/'figures/family_browser.html').write_text(html)
    print(dict(filters))
if __name__=='__main__':assemble()
