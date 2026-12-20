"""Gate 1 only. Each square is a real prefix response in the frozen ledger."""
from pathlib import Path
import os
R=Path(__file__).resolve().parents[1]
os.environ['MPLCONFIGDIR']=str(R/'.mplconfig')
os.environ['XDG_CACHE_HOME']=str(R/'.mplconfig')
import matplotlib
matplotlib.use('Agg')
from matplotlib import pyplot as plt
from matplotlib.patches import Rectangle,Polygon,Circle
from matplotlib.font_manager import FontProperties
from common import *
from group_facts import read_csv
def render():
    fontpath=next(p for p in ['/System/Library/Fonts/Hiragino Sans GB.ttc','/System/Library/Fonts/STHeiti Medium.ttc','/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc'] if Path(p).exists())
    zh=FontProperties(fname=fontpath)
    ink='#132F43';quiet='#415F73';line='#DAE3E8';sub='#F0F5F7';warm='#FAEFE3';orange='#DC662A'
    coded=['#DFE6EB','#82B6D9','#007E73']
    fig=plt.figure(figsize=(14.6,9.3),dpi=125,facecolor='#FFFFFF')
    ax=fig.add_axes([0,0,1,1]);ax.set_xlim(0,1460);ax.set_ylim(930,0);ax.set_axis_off()
    def t(x,y,s,size=11,color=ink,bold=False,anchor='left',en=False):
        kw={} if en else dict(fontproperties=zh)
        ax.text(x,y,str(s),color=color,ha=anchor,va='center',fontweight='bold' if bold else 'normal',fontsize=size,**kw)
    def rect(x,y,w,h,col):ax.add_patch(Rectangle((x,y),w,h,color=col,linewidth=0))
    def cell(x,y,cat,cut):
        rect(x-13,y-12,26,24,coded[cat])
        if cut:ax.add_patch(Polygon([(x+2,y-12),(x+13,y-12),(x+13,y-1)],closed=True,color=orange,linewidth=0))
    qs=read(R/'data/calibration.json')
    rows={a['id']:a for a in read(R/'analysis/metrics.json') if a['arm']=='prefix'}
    events={q['id']:read(R/'logs/runs'/q['id']/'prefix.json')['events'] for q in qs}
    book={x['q']:x for x in read_csv('cost_by_arm.csv') if x['arm']=='prefix'}
    require(len(qs)==14 and set(rows)==set(book)==set(events),'incomplete prefix')
    a=sum(x['solved'] for x in rows.values());cuts=sum(x['truncated'] for x in rows.values() if not x['solved'])
    total=sum(x['truncated'] for x in rows.values())
    t(45,31,'DTR   /   GATE 1     •     STEP-5     /     LEAN 4',11,'#007E73',True,en=True)
    t(45,75,'四席团队的三轮校准',24,ink,True)
    t(1414,77,f'{a} / 14 题解出    ·    {cuts} / {total} 次截断集中在未解题',16,ink,True,'right')
    for x,k,l in [(54,2,'完整证明通过'),(245,1,'仅辅助引理通过'),(464,0,'均未通过'),(622,0,'达到输出上限')]:
        cell(x,128,k,x==622);t(x+23,128,l,11)
    t(1414,128,'每格代表一次真实调用。每轮从左到右依次为第 1 至 4 席。',11,quiet,anchor='right')
    rect(40,156,1380,48,ink)
    for x,label in [(55,'难度'),(119,'编号'),(205,'题族')]:t(x,180,label,11,'white')
    for x,label in [(549,'第 1 轮'),(715,'第 2 轮'),(881,'第 3 轮'),(1034,'首次解出'),(1148,'私有 / 公开'),(1260,'截断数'),(1360,'元 / 题')]:
        t(x,180,label,11,'white',anchor='center')
    ordered=sorted(qs,key=lambda q:(q['stratum'],-rows[q['id']]['solved']))
    for j,q in enumerate(ordered):
        k=q['id'];e=events[k];m=rows[k];y=225+j*41
        if not m['solved']:rect(40,y-20,1380,40,warm)
        elif j%2:rect(40,y-20,1380,40,sub)
        if j and ordered[j-1]['stratum']!=q['stratum']:rect(40,y-21,1380,1.5,line)
        t(69,y,q['stratum'],11,quiet,True,'center',True);t(119,y,k,11,ink,True,en=True)
        t(205,y,q['family'],11)
        for c,h in enumerate(e):
            x=549+166*(c//4)+33*(c%4-1.5)
            cat=2 if h['verified'] else int(bool((h['lemma'] or {}).get('ok')))
            cell(x,y,cat,h['finish']=='length')
        t(1034,y,'第 '+str(m['first'])+' 轮' if m['first'] else '未解',11,quiet if m['first'] else '#A3441F',anchor='center')
        t(1148,y,f"{m['private']}  /  {m['public']}",11,ink,False,'center',True)
        t(1260,y,m['truncated'],11,orange if m['truncated'] else quiet,True,'center',True)
        t(1360,y,format(float(book[k]['amount_cny']),'.4f')+('' if book[k]['basis'].startswith('matched') else '*'),11,ink,False,'center',True)
    rect(40,779,1380,1.2,line)
    t(45,811,'浅橙底为进入工程复放的 3 道题。每题均完成 12 次调用。引理按提交计数，重复命题仍计入。',11,quiet)
    t(45,846,'A、B、C 为预先划分的由易到难三层。单题费用按账单窗口计算，带 * 的题在同一结算窗口内按实测 token 分摊。',11,quiet)
    t(45,881,'截断包含推理与正文合计用满 2,048 token 的回复。图中仅含校准前缀，不含后缀与单轮配额诊断。',11,quiet)
    fig.savefig(R/'figures/gate1_prefix.png',dpi=135,facecolor='white')
    plt.close(fig)
if __name__=='__main__':render()
