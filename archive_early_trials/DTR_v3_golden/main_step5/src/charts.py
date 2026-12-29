"""Publication figures from dual-checked primary blocks, aggregate-only."""
from common import *
for env,sub in [('MPLCONFIGDIR','mpl'),('XDG_CACHE_HOME','cache')]:
    z=ROOT/'work'/sub;z.mkdir(exist_ok=True);os.environ[env]=str(z)
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib import font_manager as fm,ticker,lines,patches
import numpy as np
fontpath='/System/Library/Fonts/Hiragino Sans GB.ttc'
fm.fontManager.addfont(fontpath)
font=fm.FontProperties(fname=fontpath).get_name()
ink='#112D44';dim='#4E6373';grid='#DBE4E9';on='#007769';off='#A54820';blue='#295CB2';muted='#ABBECB';warm='#F4E8D6';bg='#FAFBFC'
plt.rcParams.update({'font.family':font,'font.weight':300,'axes.titleweight':600,'figure.facecolor':bg,'axes.facecolor':bg,'text.color':ink,'axes.labelcolor':ink,'xtick.color':dim,'ytick.color':dim,
   'axes.unicode_minus':False,'axes.spines.right':False,'axes.spines.top':False,'axes.spines.left':False,'axes.edgecolor':grid,
   'xtick.major.size':0,'ytick.major.size':0,'xtick.major.pad':8,'ytick.major.pad':6,'font.size':10.5,'axes.titlesize':13,
   'lines.linewidth':2.15,'savefig.dpi':200,'pdf.fonttype':42,'ps.fonttype':42})
Q=np.arange(5);names=['开通信','关通信'];COL=[on,off]
def page(j,title,sub,foot,h=8.7):
    f=plt.figure(figsize=(14,h))
    f.text(.063,.945,'DTR  v3     /     STEP-5     /     '+str(j).zfill(2),color=on,fontsize=10,weight=600)
    f.text(.063,.878,title,fontsize=22,weight=600);f.text(.063,.832,sub,color=dim,fontsize=11)
    f.add_artist(lines.Line2D([.063,.947],[.085,.085],transform=f.transFigure,color=grid,lw=1.2))
    f.text(.063,.043,foot,fontsize=9.6,color=dim)
    return f
def axis(f,pos,title,kind='y',perc=False):
    a=f.add_axes(pos);a.set_title(title,loc='left',pad=14,fontweight=600)
    a.grid(axis=kind,color=grid,lw=.8);a.set_axisbelow(True)
    if perc:a.yaxis.set_major_formatter(ticker.PercentFormatter(1,decimals=0))
    return a
def setk(a):
    a.set_xticks(Q,[str(x)+' 席' for x in Q]);a.set_xlim(-.32,4.32)
def line(a,y,j,**kw):
    return a.plot(Q,y,color=COL[j],marker=('o','s')[j],ms=6 if j==0 else 5.4,mfc=COL[j] if not j else bg,mew=1.7,
                 ls=('-','--')[j],label=names[j],**kw)
def legend(a,n=2,loc='best'):
    a.legend(ncol=n,loc=loc,frameon=False,fontsize=10.5,handlelength=2,columnspacing=1.6)
def finish(f,name):
    FIG.mkdir(exist_ok=True)
    for suffix in ('pdf','png'):f.savefig(FIG/(name+'.'+suffix),metadata={'Creator':'DTR v3 • offline audit'})
    plt.close(f)
def dose(t):
    n=t['n'];d=t['distribution']
    f=page(1,'固定十二次响应，各档有多少题通过 Lean','首轮主块共 '+str(n)+' 道独立未解题。每题各做十次实验，共用两轮前缀。误差线为单档 95% Wilson 区间。','左图点位略微错开。误差线用于描述单档成功率，配对主检验详见报告。右图按题计数，重复块单独统计。')
    a=axis(f,[.075,.20,.474,.52],'A    换掉几席与团队解题率',perc=True)
    peaks=[]
    for j,g in enumerate(('on','off')):
        y=np.array([t['curves'][f'main/{g}{k}/full']['rate'] for k in Q])
        z=1.95996398454;w=1+z*z/n;m=(y+z*z/(2*n))/w;h=z*np.sqrt(y*(1-y)/n+z*z/(4*n*n))/w
        peaks+=list(m+h)
        a.errorbar(Q+(2*j-1)*.045,y,yerr=[y-m+h,m+h-y],color=COL[j],fmt=['o-','s--'][j],capsize=4,elinewidth=1.2,ms=6,mfc=[on,bg][j],mew=1.5,label=names[j])
    a.set_ylim(0,min(1.06,max(peaks)*1.25));setk(a);legend(a,loc='upper left')
    b=axis(f,[.625,.20,.318,.52],'B    每题十档中有几档成功')
    b.bar(range(11),d,color=[off]+[muted]*9+[on],width=.67)
    for i,y in enumerate(d):b.text(i,y+.02*max(d),str(y),ha='center',fontsize=10.4)
    b.set_xticks(range(11));b.set_ylim(0,max(d)*1.2);b.yaxis.set_major_locator(ticker.MaxNLocator(5,integer=True));b.set_xlabel('成功档数',labelpad=12);b.yaxis.set_major_formatter(ticker.StrMethodFormatter('{x:.0f} 题'))
    finish(f,'01_dose')
def efficiency(t):
    n=t['n'];median=t['median_times_2']/2
    f=page(2,'把消耗算进去，剂量曲线如何变化',f'等量回放以开通信全保留的中位数 {median:,.1f} token 为基准。每次纳入四席整轮，超额轮及其后所有轮均舍弃。','效率分子均为已解题数。总 token 包含输入。输出已含推理。每元按含待结估算的分摊费用计算。所有曲线只计主块后缀。',9.7)
    caps=[50,75,100,125]
    values=[x['solved']/n for x in t['cuts'].values()]
    for j,pct in enumerate(caps):
        cap=t['cuts']['on0/'+str(pct)]['cap']
        a=axis(f,[.067+j*.229,.515,.185,.20],f'{pct}%   /   {cap:,} token',perc=True)
        for i,g in enumerate(('on','off')):line(a,[t['cuts'][g+str(k)+'/'+str(pct)]['solved']/n for k in Q],i)
        a.set_ylim(0,max(.12,min(1.1,max(values)*1.18)));setk(a)
        a.yaxis.set_major_locator(ticker.MaxNLocator(4));a.tick_params(axis='x',labelsize=9.5)
    f.legend(handles=a.lines[:2],loc='upper right',bbox_to_anchor=(.95,.93),frameon=False,ncol=2)
    for j,(col,title) in enumerate([('per_million_total','每百万总 token'),('per_million_output','每百万输出 token'),('per_yuan','每元费用')]):
        a=axis(f,[.067+j*.303,.165,.26,.215],title+'解题数')
        for i,g in enumerate(('on','off')):
            for z,mode in enumerate(('full','deploy')):
                y=[t['curves'][f'main/{g}{k}/{mode}'][col] for k in Q]
                a.plot(Q,y,color=COL[i],linestyle='-' if z==0 else ':',marker='os'[i],ms=5,mfc=bg if i else on,lw=(2,2.5)[z])
        setk(a);a.set_ylim(0,a.get_ylim()[1]*1.12)
    f.text(.946,.445,'下排实线为跑满三轮，点线为首胜轮末即停',ha='right',fontsize=9.4,color=dim)
    finish(f,'02_tokens')
def bars(a,labels,series,colors,legend_labels,percent=False):
    x=np.arange(len(labels));size=.76/len(series)
    for j,z in enumerate(series):
        a.bar(x+size*(j-(len(series)-1)/2),z,width=size*.9,color=colors[j],label=legend_labels[j])
    a.axhline(0,color=dim,lw=.8);a.set_xticks(x,labels);a.tick_params(axis='x',labelsize=9.8)
    if percent:a.yaxis.set_major_formatter(ticker.PercentFormatter(1,decimals=0))
    a.margins(y=.3);a.legend(frameon=False,ncol=len(series),loc='upper left',fontsize=9.3,handlelength=1.1,columnspacing=1.1)
def mechanisms(t,v):
    f=page(3,'重置席位后，哪些人在继续推进证明','仅统计主块。上排比较保留席和两端点的表现，下排追踪私有引理与策略延续。','溢出为全保留同席的配对差。采用引理要求内核依赖且有推进。延续只比较末前缀与首后缀均可识别的策略，均为机制描述。',9.85)
    m=t['mechanism'];labels=['开 1','开 2','开 3','关 1','关 2','关 3']
    a=axis(f,[.075,.515,.385,.204],'A    保留席的过证率变化（百分点）')
    bars(a,labels,[[100*m[k]['S_keep'] for k in MID]],[blue],['相对同席全保留'])
    b=axis(f,[.555,.515,.392,.204],'B    救回、丢失及相对组合的净增题数')
    bars(b,labels,[[m[k]['R'] for k in MID],[-m[k]['L'] for k in MID],[m[k]['net'] for k in MID]],[on,off,blue],['救回','丢失（负向）','相对组合'])
    c=axis(f,[.075,.167,.385,.205],'C    严格筛选的私有引理有多少可见、多少被使用',perc=True)
    d=axis(f,[.555,.167,.392,.205],'D    前后轮首个可识别策略相同的比例',perc=True)
    for i,g in enumerate(('on','off')):
        K=[v[f'{g}{k}/strict'] for k in Q];st=[t['strategy'][f'main/{g}{k}'] for k in Q]
        div=lambda x,y:x/y if y else float('nan')
        for j,key in enumerate(('accessible','used')):
            y=[div(z[key],z['groups']) for z in K]
            c.plot(Q,y,color=COL[i],marker='os'[i],ls=['-',':'][j],mfc=bg if i else on,ms=5,label=['开','关'][i]+['可见','使用'][j])
        for j,key in enumerate(('keep','reset')):
            y=[div(z[key+'_same'],z[key+'_comparable']) for z in st]
            d.plot(Q,y,color=COL[i],marker='os'[i],ls=['-',':'][j],mfc=bg if i else on,ms=5,label=['开','关'][i]+['保留','重置'][j])
    for a in (c,d):
        setk(a);a.set_ylim(-.045,1.03)
        a.legend(loc='lower center',bbox_to_anchor=(.5,-.405),frameon=False,ncol=4,fontsize=9.4,handlelength=1.4,columnspacing=1.2)
    finish(f,'03_mechanisms')
def stability(t):
    n=t['repeat_n'];nn=t['n'];fl=t['flip'];f=page(4,'换一组随机种子，哪些结果能复现',f'{n} 道题各重跑十档。左图统计同一题同一档的变化，右图让有重复的题先做两次平均，再与其余题等权合并。','转胜与转败均按题计，重复不增加独立样本数。斜线表示平均后与初次成功率完全相同，标记数字为清空席数。')
    a=axis(f,[.076,.195,.411,.52],'A    同题同档的结果翻转',kind='x')
    ix=np.arange(10)
    a.barh(ix,[fl[k]['up'] for k in ARMS],height=.56,color=on,label='败转胜')
    a.barh(ix,[-fl[k]['down'] for k in ARMS],height=.56,color=off,label='胜转败')
    a.set_yticks(ix,ARMS);a.invert_yaxis();a.axvline(0,color=dim,lw=.9);a.axhline(4.5,color=grid,lw=1)
    width=max(max(z['up'],z['down']) for z in fl.values())+1.4
    for i,k in enumerate(ARMS):
        z=fl[k]
        for num,direction in [(z['up'],1),(z['down'],-1)]:a.text((num+.27)*direction,i,str(num),ha='center',va='center',fontsize=9.6)
    a.set_xlim(-width,width);a.xaxis.set_major_formatter(ticker.FuncFormatter(lambda x,_:str(abs(int(x)))));a.xaxis.set_major_locator(ticker.MaxNLocator(7,integer=True));a.legend(loc='lower center',bbox_to_anchor=(.5,-.185),frameon=False,ncol=2)
    b=axis(f,[.584,.195,.354,.52],'B    同题先平均后的敏感性',perc=True)
    pts=[(t['curves'][f'main/{a}/full']['rate'],fl[a]['averaged_twice']/2/nn) for a in ARMS]
    lo=max(0,min(min(x) for x in pts)-.025);hi=min(1,max(max(x) for x in pts)+.035)
    b.plot([lo,hi],[lo,hi],color=muted,lw=1.5,ls='--')
    offsets=[(7,5),(7,-13),(-14,6),(-15,-12),(1,15),(-4,-19),(16,0),(-23,-2),(18,12),(-20,14)]
    placed=[]
    for i,(x,y) in enumerate(pts):
        j=i//5;c=COL[j]
        b.scatter([x],[y],s=61,marker='os'[j],facecolor=c if j==0 else bg,edgecolor=c,linewidth=1.6,zorder=4,label=names[j] if i%5==0 else None)
        for dx,dy in offsets:
            z=(x+dx/348*(hi-lo),y+dy/326*(hi-lo))
            if all(abs(z[0]-u)>.036*(hi-lo) or abs(z[1]-v)>.047*(hi-lo) for u,v in placed):break
        placed.append(z);b.annotate(str(i%5),(x,y),xytext=(dx,dy),textcoords='offset points',color=c,fontsize=10)
    b.set_xlim(lo,hi);b.set_ylim(lo,hi);b.set_xlabel('首次主块成功率',labelpad=9);b.set_ylabel('题内平均后的成功率',labelpad=9)
    values=[v for v in ticker.MaxNLocator(6).tick_values(lo,hi) if lo+.02*(hi-lo)<v<hi-.01*(hi-lo)]
    b.set_xticks(values);b.set_yticks(values);b.xaxis.set_major_formatter(ticker.PercentFormatter(1,decimals=1));b.yaxis.set_major_formatter(ticker.PercentFormatter(1,decimals=1));legend(b,loc='upper left')
    finish(f,'04_repeats')
def render():
    obj=read(ANA/'DualStatistics.json');require(obj['status']=='PASS','no unreconciled plots')
    t=obj['main'];dose(t);efficiency(t);mechanisms(t,obj['knowledge']);stability(t)
    signal('4 figure pairs saved')
if __name__=='__main__':render()
