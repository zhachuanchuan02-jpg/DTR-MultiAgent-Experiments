"""Four publication figures, rendered exclusively from the closed, reconciled analysis."""
from pathlib import Path
import os
P=Path(__file__).resolve().parents[1]
os.environ['MPLCONFIGDIR']=str(P/'.plotconfig')
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.font_manager import FontProperties
from matplotlib.ticker import PercentFormatter,MaxNLocator
from matplotlib.patches import Rectangle
from matplotlib.lines import Line2D
from common import read,put,fhash
from tables import table
from prior import guard
F=P/'figures';A=P/'analysis'
navy='#142e45';blue='#186eaa';green='#087868';orange='#be4a1b';pale='#e2eaf0';gray='#556b7d';paper='#ffffff';rose='#b43555';gold='#9c6414'
CJK=Path('/System/Library/Fonts/STHeiti Medium.ttc')
cn=FontProperties(fname=str(CJK))if CJK.is_file()else FontProperties(family='sans-serif')
matplotlib.rcParams.update({'font.size':11,'axes.spines.top':False,'axes.spines.right':False,
    'axes.spines.left':False,'axes.spines.bottom':False,'figure.facecolor':paper,'axes.facecolor':paper,
    'axes.axisbelow':True,'axes.labelcolor':gray,'text.color':navy,'xtick.color':gray,'ytick.color':gray,
    'xtick.major.size':0,'ytick.major.size':0,'legend.frameon':False,'lines.solid_capstyle':'round',
    'pdf.fonttype':42,'savefig.dpi':200,'svg.fonttype':'path','svg.hashsalt':'DTR-stage-two-2026'})
def txt(f,x,y,t,s=11,c=navy,ha='left',**kw):return f.text(x,y,t,ha=ha,va='center',fontproperties=cn,fontsize=s,color=c,**kw)
def base(num,title,en,note,h=8.1):
    f=plt.figure(figsize=(13.6,h))
    f.text(.047,.951,'DTR   /   LEAN 4      +      STEP-5      /      STAGE 2       ·       FIG. 0'+str(num),fontsize=10,color=green,weight='bold',va='center')
    txt(f,.047,.878,title,22)
    f.text(.952,.949,en,ha='right',va='center',fontsize=10,color=gray,weight='bold')
    for y in [.812,.093]:
        f.add_artist(Line2D([.047,.953],[y,y],color=pale,lw=1.4,transform=f.transFigure))
    txt(f,.047,.05,note,10.3,gray)
    return f
def panel(f,x,y,k,t):
    f.text(x,y,k,fontsize=12.3,va='center',color=green,weight='bold')
    txt(f,x+.027,y,t,13.2)
def report(f,name):
    for ax in f.axes:
        for a in (ax.xaxis,ax.yaxis):
            low,high=sorted(a.get_view_interval())
            ticks=[v for v in a.get_majorticklocs() if low-1.e-8<=v<=high+1.e-8]
            if ticks:a.set_ticks(ticks)
    f.canvas.draw()
    canvas=f.canvas.get_renderer(); outside=[]
    for a in f.findobj(matplotlib.text.Text):
        if not a.get_visible()or not a.get_text():continue
        b=a.get_window_extent(canvas)
        if b.x0< -1 or b.x1>f.bbox.width+1 or b.y0< -2 or b.y1>f.bbox.height+1:outside.append(a.get_text())
    assert not outside,(name,outside)
    for ext in ['png','pdf','svg']:
        f.savefig(F/(name+'.'+ext),dpi=200,metadata=({'CreationDate':None,'ModDate':None}if ext=='pdf'else {'Date':None} if ext=='svg'else None))
    plt.close(f)
def bar(d):return d['mean'],d['lo'],d['hi']
def interval(ax,d,y,col,mark='o',s=7):
    m,l,h=bar(d)
    if m is None:return
    ax.hlines(y,l,h,color=col,lw=2)
    ax.plot([l,h],[y,y],marker='|',color=col,ls='none',ms=7)
    ax.plot(m,y,marker=mark,color=col,ls='none',ms=s,mec='white',mew=.7,zorder=3)
def gridx(ax):
    ax.grid(axis='x',color=pale,lw=.9);ax.xaxis.set_major_locator(MaxNLocator(nbins=5))
    ax.xaxis.set_major_formatter(PercentFormatter(1,decimals=0))
    ax.tick_params(axis='both',labelsize=10,pad=8)
def scale(d,minw=.08):
    return max([minw]+[abs(t[k])*1.17 for t in d for k in ('lo','hi')if t[k]!=None])
def signed(m):
    return ('+'if m>0 else '−' if m<0 else '')+f'{abs(m)*100:.1f}'
def frac(v):return f"{int(v['num'])}/{int(v['den'])}"
def labelarm(q):return q[:-1].upper()+'  ·  '+q[-1]
def dose(s):
    d=s['dist']
    f=base(1,'私有轨迹重置比例与团队解题率','DOSE–RESPONSE     /     PAIRED OUTCOMES',
        '36 个独立未解题族的首次块。误差线为 20,000 次题族整块重采样的 95% 区间。关通信只实测 0、2、4 席，虚线连接实测点。')
    panel(f,.047,.76,'A','团队解题率'); panel(f,.633,.76,'B','半清相对两端的配对差')
    ax=f.add_axes([.092,.232,.483,.414])
    ax.grid(axis='y',color=pale,lw=1);ax.set_xlim(-.32,4.33)
    hi=max(d['P.'+a]['hi']for a in arms)
    ax.set_ylim(0,min(1.12,max(.35,hi+.16)))
    ax.set_xticks(range(5),['0%','25%','50%','75%','100%']);ax.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
    ax.yaxis.set_major_locator(MaxNLocator(nbins=6));ax.tick_params(pad=8)
    for arm,j,color,marker,delta in [('on',[0,1,2,3,4],green,'o',-.045),('off',[0,2,4],blue,'s',.045)]:
        x=np.array(j)+delta;ys=[d['P.'+arm+str(k)]for k in j]
        y,l,h=np.array([bar(v)for v in ys]).T
        ax.errorbar(x,y,yerr=[y-l,h-y],fmt=marker,ls='-'if arm=='on'else '--',lw=2.1,ms=8.5,elinewidth=1.6,
            capsize=4,color=color,mec='white',mew=1,zorder=3)
        for x0,y0,t,u in zip(x,y,ys,h):
            dx=(-13 if arm=='on'else 15)
            ax.annotate(f"{int(t['num'])}",xy=(x0,u),xytext=(dx,7),textcoords='offset points',
               ha='center',fontsize=11,weight='bold',color=color)
    txt(f,.337,.153,'清空私有轨迹的席位比例',11,gray,'center')
    txt(f,.091,.696,'●   开通信',12,green);txt(f,.211,.696,'■   关通信',12,blue)
    txt(f,.571,.696,'数字为解出题数',10,gray,'right')
    keys=['on2.d0','on2.d4','off2.d0','off2.d4','Gamma20','Gamma24']
    labels=['开   2−0','开   2−4','关   2−0','关   2−4','Γ 20','Γ 24']
    b=f.add_axes([.712,.253,.169,.41]);w=scale([d[k]for k in keys],.15)
    b.set_xlim(-w,w);b.set_ylim(-.6,5.6);b.set_yticks(range(6),labels[::-1],fontproperties=cn)
    gridx(b);b.xaxis.set_major_locator(MaxNLocator(nbins=3));b.axvline(0,lw=1.3,color=gray)
    for i,k in enumerate(keys):
        col=[green,green,blue,blue,navy,navy][i]
        interval(b,d[k],5-i,col,'o'if i<2 else's'if i<4 else'D')
        b.text(1.40,5-i,signed(d[k]['mean']),transform=b.get_yaxis_transform(),color=col,ha='right',va='center',fontsize=11)
    txt(f,.948,.696,'差值（百分点）',10,gray,'right')
    txt(f,.633,.154,'单侧交并检验',11,gray)
    f.text(.95,.154,'p = '+format(s['primary'],'.4g'),ha='right',va='center',fontsize=14,weight='bold')
    report(f,'01_dose_response')
def decomposition(s):
    d=s['dist'];mid=['on1','on2','on3','off2']
    f=base(2,'保留席的变化与团队救回、丢失','RETAINED SEATS     /     TEAM DECOMPOSITION',
       '组合差按两端相应席位的并集计算。净变化为实跑混合结果减去组合值，含后端随机波动。各分量先按题求差，再等权平均。')
    panel(f,.047,.757,'A','保留席相对全留的成功率差');panel(f,.549,.757,'B','团队救回与丢失题数')
    a=f.add_axes([.123,.473,.342,.212]);w=scale([d[m+'.S']for m in mid]);a.set_xlim(-w,w);a.set_ylim(-.55,3.55)
    a.set_yticks(range(4),list(map(labelarm,mid[::-1])))
    gridx(a);a.axvline(0,color=gray)
    for i,m in enumerate(mid):interval(a,d[m+'.S'],3-i,green if i<3 else blue)
    b=f.add_axes([.631,.473,.305,.212]);b.set_ylim(-.55,3.55)
    b.set_yticks(range(4),list(map(labelarm,mid[::-1])));b.tick_params(axis='both',labelsize=10,pad=8)
    m0=max(1,max(d[m+'.'+k]['num']for m in mid for k in 'RL')); b.set_xlim(-m0-1.5,m0+1.5)
    b.axvline(0,color=gray,lw=1);b.xaxis.set_major_locator(MaxNLocator(integer=True,nbins=6));b.grid(axis='x',color=pale)
    for i,m in enumerate(mid):
        for k,x,col in [('L',-1,orange),('R',1,green)]:
            v=x*d[m+'.'+k]['num'];b.barh(3-i,v,.49,color=col)
            b.text(v+x*.35,3-i,str(abs(int(v))),ha='right'if x<0 else 'left',va='center',color=col,weight='bold')
    txt(f,.937,.754,'← 丢失 L      救回 R →',10.4,gray,'right')
    panel(f,.047,.373,'C','剂量效应的两部分（百分点）')
    txt(f,.549,.374,'R 为双端皆败而混合成功，L 为至少一端成功而混合失败。',10.35,gray)
    xx=[.092,.237,.377,.517,.659,.799,.931]
    for u,t in zip(xx,['实跑臂','组合差 vs 全留','净变化','总差 vs 全留','组合差 vs 全清','净变化','总差 vs 全清']):txt(f,u,.311,t,10.25,gray,'center')
    for i,m in enumerate(mid):
        y=.266-.043*i
        if i%2==0:f.add_artist(Rectangle((.047,y-.019),.906,.038,transform=f.transFigure,fc='#f3f6f8',ec='none',zorder=-1))
        f.text(xx[0],y,labelarm(m),fontsize=10.5,color=green if i<3 else blue,ha='center',va='center',weight='bold')
        for j,k in enumerate(['comp0','net','d0','comp4','net','d4'],1):
            v=d[m+'.'+k]['mean'];col=navy if k.startswith('d')else orange if v<0 else green if v>0 else gray
            f.text(xx[j],y,signed(v),fontsize=11,color=col,ha='center',va='center',weight='bold'if k.startswith('d')else'normal')
    report(f,'02_decomposition')
def mechanisms(s):
    d=s['dist']
    f=base(3,'轨迹保留、引理复用与策略多样性','MECHANISMS     /     DESCRIPTIVE',
       'A、B 使用开通信半清臂。C 以命题组 × 主臂计次，按实际可读取机会另算分母。D 的旧错命中按调用计，同轮同错按席位对计。',8.75)
    panel(f,.047,.76,'A','各角色保留与重置后的解题率')
    panel(f,.547,.76,'B','各席位保留与重置后的解题率')
    blocks=[[('role1','结构'),('role2','代数'),('role3','构造'),('role4','替代')],[('seat'+str(j),'座席 '+str(j))for j in range(1,5)]]
    mx=max([.25]+[d[f'on2.{k}.{g}.y']['hi']for col in blocks for k,_ in col for g in ['keep','reset']])
    for j,((x,w),items) in enumerate(zip([(.134,.314),(.626,.314)],blocks)):
        ax=f.add_axes([x,.479,w,.198]);ax.set_xlim(-.02,min(1.03,1.13*mx));ax.set_ylim(-.55,3.55)
        ax.set_yticks(range(4),[t[1]for t in items[::-1]],fontproperties=cn);gridx(ax)
        for i,(k,_) in enumerate(items):
            for m,dy,col in [('keep',.15,green),('reset',-.15,orange)]:
                interval(ax,d[f'on2.{k}.{m}.y'],3-i+dy,col,'o'if m=='keep'else's',6.8)
        txt(f,x,.710,'●  保留',11,green);txt(f,x+.086,.710,'■  重置',11,orange)
        txt(f,x+w,.710,'题族重采样 95% 区间',10,gray,'right')
    panel(f,.047,.38,'C','已核私人引理的复用')
    for x,t in zip([.047,.27,.388],['嵌套口径','全部机会','可读取机会']):txt(f,x,.316,t,10.6,gray,'left'if x==.047 else'center')
    for i,(k,t)in enumerate([('board_outside','旧板外'),('never_public','历史未公开'),('strict','再排除一步可证')]):
        y=.265-.052*i
        txt(f,.047,y,t,11.25)
        for x,metric in [(.27,'used'),(.388,'reachable')]:
            p=d['VLR.'+k+'.all.'+metric]
            f.text(x,y,frac(p) if p['den']else 'NA',va='center',ha='center',fontsize=12.3,weight='bold',color=green if i==2 else navy)
    panel(f,.512,.38,'D','错误重现与每轮主要策略类数')
    col=[('err_hits','旧错命中'),('same','同轮同错'),('diversity_sum','策略类数')]
    for i,(k,t)in enumerate(col):
        x=.549+.147*i
        txt(f,x+.052,.321,t,10.6,gray,'center')
        ax=f.add_axes([x,.164,.106,.123]);ax.set_xlim(-.3,4.3)
        for a,js,c,h in [('on',[0,1,2,3,4],green,'o-'),('off',[0,2,4],blue,'s--')]:
            m=[d[a+str(v)+'.'+k]['mean']for v in js]
            ax.plot(js,m,h,c=c,lw=1.55,ms=4.8)
        ax.set_xticks([0,2,4],['0','2','4']);ax.yaxis.set_major_locator(MaxNLocator(nbins=3));ax.tick_params(labelsize=9)
        if i<2:ax.yaxis.set_major_formatter(PercentFormatter(1,decimals=1))
        ax.set_ylim(bottom=0,top=max(ax.get_ylim()[1]*1.1,.015 if i<2 else 1));ax.grid(axis='y',color=pale)
    txt(f,.551,.118,'横轴为重置席数',9.5,gray);txt(f,.822,.118,'● 开通信',9.5,green,'right');txt(f,.945,.118,'■ 关通信',9.5,blue,'right')
    report(f,'03_mechanisms')
def stability(s):
    d=s['dist'];data=table(A/'resampling.csv');ids=list(dict.fromkeys(x['q']for x in data))
    mat={(t['q'],t['arm']):(int(t['first']),int(t['second']))for t in data}
    assert len(ids)==12 and len(mat)==96
    pal={(1,1):navy,(0,0):'#e4ecf1',(0,1):green,(1,0):orange}
    f=base(4,'同快照独立重采后的成败变化','REPLICATED BLOCKS     /     STABILITY',
        '12 个预抽题族的角色、掩码和前缀均固定，重排臂序并独立采样。右图仍以 36 题等权估计。重复块只用于敏感性分析。',8.7)
    panel(f,.047,.759,'A','原块与重复块的逐臂对照')
    ax=f.add_axes([.112,.222,.417,.462]);ax.set_xlim(-.5,7.5);ax.set_ylim(11.5,-.5)
    ax.set_yticks(range(12),ids);ax.set_xticks(range(8),[labelarm(a).replace('  ·  ',' ')for a in arms]);ax.tick_params(labelsize=9.5,pad=7)
    ax.xaxis.tick_top()
    for i,q in enumerate(ids):
        for j,a in enumerate(arms):
            z=mat[q,a];ax.add_patch(Rectangle((j-.465,i-.44),.93,.88,fc=pal[z],ec='none'))
            if sum(z)==1:ax.text(j,i,'+' if z[1]else '−',color='white',ha='center',va='center',weight='bold',size=13)
    ax.axvline(4.5,color=gray,lw=.75)
    for j,a in enumerate(arms):
        n=int(d['rep.'+a+'.flip']['num']);ax.text(j,12.14,f'{n}/12',ha='center',va='center',weight='bold',color=gray,fontsize=9.6,clip_on=False)
    txt(f,.094,.197,'翻转',10,gray,'right')
    for i,(k,t)in enumerate([((0,0),'均失败'),((1,1),'均成功'),((0,1),'转为成功'),((1,0),'转为失败')]):
        x=.063+.121*i;f.add_artist(Rectangle((x,.13),.013,.019,transform=f.transFigure,fc=pal[k],ec='none'));txt(f,x+.021,.14,t,10.7)
    panel(f,.586,.759,'B','每题等权的敏感性分析')
    b=f.add_axes([.689,.303,.243,.335])
    labs=['开   2−0','开   2−4','Γ 20','Γ 24']
    b.set_ylim(-.58,3.58);b.set_yticks(range(4),labs[::-1],fontproperties=cn);gridx(b);b.axvline(0,color=gray,lw=1)
    rows=[]
    for i,metric in enumerate(['d0','d4','Gamma20','Gamma24']):
        t=[d[('on2.' if i<2 else '')+metric],d['average.'+metric],d['substitute.'+metric]]
        rows+=t
        for u,y,c,m in zip(t,[.22,0,-.22],[navy,green,blue],['o','s','D']):interval(b,u,3-i+y,c,m,6.6)
    x=scale(rows,.12);b.set_xlim(-x,x)
    txt(f,.594,.697,'● 原样本',10.3,navy);txt(f,.697,.697,'■ 先取块均值',10.3,green);txt(f,.837,.697,'◆ 重采替换',10.3,blue)
    v=d['rep.all.flip'];txt(f,.595,.207,'翻转次数',11.5,gray)
    f.text(.946,.207,frac(v)+'   ·   '+format(v['mean'],'.1%'),va='center',ha='right',weight='bold',fontsize=16,color=green)
    txt(f,.595,.149,'翻转率的题族重采样 95% 区间',10.2,gray)
    f.text(.946,.149,format(v['lo'],'.1%')+' – '+format(v['hi'],'.1%'),va='center',ha='right',fontsize=11)
    report(f,'04_stability')
arms=('on0','on1','on2','on3','on4','off0','off2','off4')
def main():
    guard();F.mkdir(exist_ok=True);s=read(A/'statistics_a.json')
    assert s['n']==36 and s['repeats']==12 and s['boot']==20000
    for fn in (dose,decomposition,mechanisms,stability):fn(s)
    hashes={p.name:fhash(p)for p in sorted(F.glob('0*.*'))if p.suffix in ('.pdf','.svg','.png')}
    assert len(hashes)==12
    put(A/'render_checks.json',dict(files=hashes,source=fhash(A/'statistics_a.json'),off_measured=[0,2,4],canvas_overflow=0))
    print('Rendered',len(hashes),'files')
if __name__=='__main__':main()
