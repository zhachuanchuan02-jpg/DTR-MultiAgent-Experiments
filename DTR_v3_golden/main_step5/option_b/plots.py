from pathlib import Path
import os,json,csv
B=Path('option_b'); Q=B/'qa'; os.environ['MPLCONFIGDIR']=str((Q/'mpl').resolve())
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib import font_manager as fm
from matplotlib.patches import Rectangle,Patch
import numpy as np
font='/System/Library/Fonts/Hiragino Sans GB.ttc'
fm.fontManager.addfont(font)
ink='#142E43';quiet='#496378';teal='#00776E';blue='#285AA6';red='#B5492A';grid='#DAE4EB';pale='#EFF4F8'
plt.rcParams.update({'font.family':fm.FontProperties(fname=font).get_name(),'pdf.fonttype':42,'font.size':12,'font.weight':300,'axes.titleweight':300,'axes.labelweight':300,'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,'axes.spines.bottom':False,'axes.unicode_minus':False,'text.color':ink,'axes.labelcolor':ink,'xtick.color':quiet,'ytick.color':quiet,'xtick.major.size':0,'ytick.major.size':0,'xtick.major.pad':9,'ytick.major.pad':7})
r=json.load(open(B/'results.json'));o=r['outcomes'];A=r['arms'];M=o['main'];F=o['flip']
def color(a):return teal if a.startswith('on') else blue
def start(i,t,s,foot):
 f=plt.figure(figsize=(15.5,9.6),facecolor='white')
 f.text(.053,.946,'DTR   /   STEP-5      +      '+str(i).zfill(2)+'   /   04',size=12,color=teal)
 f.text(.947,.946,'方案 B    •    150/150 主实验题    /    15/18 完整重复块',size=12,color=quiet,ha='right')
 f.text(.053,.883,t,size=26)
 f.text(.053,.835,s,size=14,color=quiet)
 f.add_artist(plt.Line2D([.053,.947],[.088,.088],color=grid))
 f.text(.053,.041,foot,size=12,color=quiet)
 return f
def panel(f,pos,name,axis='x'):
 x=f.add_axes(pos);x.set_title(name,loc='left',fontsize=15,pad=17,color=ink)
 x.set_axisbelow(True)
 if axis:x.grid(axis=axis,color=grid,lw=.8)
 return x
def save(f,n):
 p=Path('figures')/('option_b_'+n)
 f.savefig(p.with_suffix('.pdf'),metadata={'CreationDate':None});f.savefig(p.with_suffix('.png'),dpi=200)
 f.savefig(Q/(n+'.png'),dpi=60);plt.close(f)
f=start(1,'全保留的样本胜题数最多，半清没有胜过两个端点','每档同一批 150 题，每题 12 席次。开通信全留解出 61 题，关通信全留解出 62 题。','点旁数字为胜题数。右图用同题开减关，横线为 20,000 次按题重抽的 95% 区间。五档等权平均差为 +0.80 个百分点。')
x=panel(f,[.08,.206,.44,.515],'A    成功率（%）','y')
for idx,(label,clr,style) in enumerate([('开通信',teal,'o-'),('关通信',blue,'s--')]):
 v=[M[a] for a in A[idx*5:idx*5+5]]
 x.plot(range(5),np.array(v)/1.5,style,color=clr,mfc='white' if idx else clr,ms=9 if idx else 7,lw=2.3,label=label,zorder=3-idx)
 for j,y in enumerate(v):x.text(j,y/1.5+(1.0 if (j==1)^(idx==1) else -1.6),str(y),ha='center',color=clr,size=14)
x.set(xticks=range(5),xlabel='清空私有状态的席数 k',yticks=range(30,46,3),ylim=(29,45),xlim=(-.25,4.25));x.legend(frameon=False,loc='upper right',ncol=2)
def forest(x,rows,keys,lim,step):
 x.axvline(0,c=quiet,lw=1,ls='--')
 for j,(v,l) in enumerate(zip(rows,keys)):
  c=color(l) if l in A else ink
  x.plot([100*v['lo'],100*v['hi']],[j,j],lw=3,c=c,alpha=.66)
  x.scatter(100*v['estimate'],j,color=c,s=58,zorder=3)
  x.text(lim[1]-.2,j,f"{100*v['estimate']:+.2f}",ha='right',va='center',color=c)
 x.set(yticks=range(len(keys)),yticklabels=keys,ylim=(len(keys)-.5,-.5),xticks=step,xlim=lim)
forest(panel(f,[.62,.206,.323,.515],'B    开通信带来的变化（百分点）'),r['same_k'],['k = '+str(i) for i in range(5)],(-9,17),[-8,-4,0,4,8,12])
save(f,'01_dose')
f=start(2,'预算越紧，领先的方案也可能不同','左侧是同一 token 上限内的成功率（%）。右侧按跑满三轮的实耗比较，条形从零起算，每列独立标度。','上限按 on0 总 token 中位数的比例向下取整，只纳入完整四席轮次。输出包含推理。成本按账单窗口分摊，均不含前缀。')
x=panel(f,[.094,.156,.315,.57],'A    等 token 截断',None)
p=[50,75,100,125]
for i,a in enumerate(A):
 u=[v for v in r['caps'] if v['arm']==a]
 for j,v in enumerate(u):
  x.add_patch(Rectangle((j-.49,i-.48),.98,.96,color=mpl.colormaps['Blues'](.1+.74*(v['rate']-.12)/.30),lw=0))
  x.text(j,i,f"{100*v['rate']:.1f}",ha='center',va='center',color='white' if v['rate']>.30 else ink)
x.set(xticks=range(4),xticklabels=[f'{j}%' for j in p],yticks=range(10),yticklabels=A,xlim=(-.5,3.5),ylim=(9.5,-.5))
for lab,a in zip(x.get_yticklabels(),A):lab.set_color(color(a))
for j,(nm,k) in enumerate([('B    题 / 百万总量','per_million_total'),('C    题 / 百万输出','per_million_output'),('D    题 / 元','per_cash_yuan')]):
 x=panel(f,[.443+.175*j,.156,.155,.57],nm,None)
 v=[t[k] for t in r['efficiency'] if t['mode']=='full']
 x.barh(range(10),v,color=[color(a) for a in A],height=.55)
 for i,z in enumerate(v):x.text(z+max(v)*.034,i,f'{z:.3f}' if j==2 else f'{z:.2f}',va='center',fontsize=11)
 x.axhline(4.5,c=grid);x.set(xlim=(0,max(v)*1.42),ylim=(9.5,-.5),xticks=[],yticks=[])
save(f,'02_tokens')
f=start(3,'开通信清两席时，保留席多成功 3 次，团队少解 7 题','对照为开通信全保留。席位计数与整题胜负衡量不同结果，以下只作机制描述。','A 为同题相对全留的保留席差及 95% 区间。B 的两类事件分母不同。C 为去掉冻结公板同句后的命题数。D 仅计前后策略都可识别的席。')
m=r['mechanism'];L=[v['arm'] for v in m]
forest(panel(f,[.092,.49,.36,.231],'A    保留席变化（百分点）'),m,L,(-16,17),[-15,-10,-5,0,5,10])
x=panel(f,[.572,.49,.36,.231],'B    丢失（左）与救回（右），单位为题')
for i,v in enumerate(m):
 for k,sign,c in [('L',-1,red),('R',1,teal)]:
  x.barh(i,v[k]*sign,color=c,height=.55);x.text((v[k]+1.6)*sign,i,str(v[k]),ha='center',va='center',size=11)
x.set(yticks=range(6),yticklabels=L,ylim=(5.5,-.5),xticks=[-30,-20,-10,0,10],xticklabels=[30,20,10,0,10],xlim=(-37,14))
x=panel(f,[.092,.154,.36,.207],'C    可访问命题与实际使用','y')
for aa,c,yshift in [(A[:5],teal,-.17),(A[5:],blue,.17)]:
 for i,a in enumerate(aa):
  h=r['knowledge'][a]['outside'];j=i+yshift
  x.bar(j,h['accessible'],width=.315,color=c,alpha=.20);x.bar(j,h['used'],width=.315,color=c)
  x.text(j,h['accessible']+3,str(h['used']),ha='center',color=c,size=11)
x.set(xticks=range(5),xticklabels=['k='+str(i) for i in range(5)],ylim=(0,110),yticks=[0,30,60,90]);x.text(2.3,92,'浅色可用，数字为已用',color=quiet,fontsize=11)
x=panel(f,[.572,.154,.36,.207],'D    策略延续率（%）','y')
for g,sty,label in [('keep','o-','保留'),('reset','s--','重置')]:
 for i,(c,lab) in enumerate([(teal,'开'),(blue,'关')]):
  v=[100*t[g+'_same']/t[g+'_comparable'] if t[g+'_comparable'] else np.nan for t in r['strategy'][i*5:i*5+5]]
  x.plot(range(5),v,sty,color=c,label=lab+'通信'+label,lw=1.9)
x.set(xticks=range(5),xticklabels=['k='+str(i) for i in range(5)],ylim=(0,104),yticks=[0,25,50,75,100]);x.legend(frameon=False,ncol=2,fontsize=10,loc='lower center')
save(f,'03_mechanisms')
f=start(4,'15/18 个完整重复块中，150 对胜负有 22 对翻转','8 对从败变胜，14 对从胜变败。翻转集中在少数题上，M055 一题占 8 对。','仅比较完整重复块，排除 M147、M217、M293 的全部复跑。每行是一道题，同一行的十对结果相互关联。右图按每档 15 对计。')
records=list(csv.DictReader(open(B/'tables/outcomes.csv')));keys=r['rep'];cc=['#E5EBEF','#526D85',teal,red]
x=panel(f,[.105,.17,.45,.56],'A    首跑与复跑逐题对照',None)
for j,t in enumerate(keys):
 b,v=[row for row in records if row['p']==t]
 for i,a in enumerate(A):
  u,w=int(b[a]),int(v[a]);c=cc[u if u==w else 2 if w else 3]
  x.add_patch(Rectangle((i-.482,j-.46),.964,.92,color=c,lw=0))
  if u!=w:x.text(i,j,'+' if w else '-',color='white',va='center',ha='center',size=14)
x.set(xticks=range(10),xticklabels=A,yticks=range(15),yticklabels=keys,ylim=(14.5,-.5),xlim=(-.5,9.5));x.tick_params(labelsize=11)
x.legend(handles=[Patch(color=c,label=t) for c,t in zip(cc,['两次败','两次胜','败转胜 (+)','胜转败 (-)'])],frameon=False,ncol=4,loc='upper center',bbox_to_anchor=(.5,-.064),fontsize=10)
x=panel(f,[.651,.17,.27,.56],'B    各档翻转数')
for i,a in enumerate(A):
 t=F[a];x.barh(i,t['up'],color=teal,height=.55);x.barh(i,t['down'],left=t['up'],color=red,height=.55)
 x.text(t['flip']+.1,i,f"{t['flip']} / 15",va='center',size=11)
x.set(yticks=range(10),yticklabels=A,ylim=(9.5,-.5),xticks=range(5),xlim=(0,5))
assert sum(t['up'] for t in F.values())==8 and r['flips_by_problem'][keys.index('M055')]==8
save(f,'04_repeats')
