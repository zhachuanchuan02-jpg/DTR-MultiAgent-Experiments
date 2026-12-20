"""Public figures from the aligned, certified table only. No access to private sources."""
from vector import *
from collections import Counter,defaultdict
import csv,io

ON='#007F83';OFF='#CC5B30';INK='#193047';MUTED='#526C81';GRID='#DCE5EB'
GRAY='#E9EFF3';GREEN='#338D6E';PURPLE='#6755A5';PAPER='#FFFFFF';GOLD='#AA7835'
PALETTE=[ON,OFF,PURPLE,GOLD,GREEN,'#3769B0','#A04178','#526C81','#A3552D','#004C58']
def pct(x):
    return 'NA' if x is None else f'{float(x)*100:.1f}%'
def number(x):
    return None if x is None else float(x)
def avg(values):return sum(values)/len(values) if values else None
def ratio2(n,d):return n/d if d else None

class Sheet(Scene):
    def __init__(self,tag,title,subtitle,caption,synthetic,h=920):
        super().__init__(1400,h)
        self.tag=tag;self.title=title;self.subtitle=subtitle
        self.caption=caption;self.synthetic=synthetic
        self.data=[]
        self.rect(0,0,1400,8,ON)
        self.text(46,46,f'DTR  /  V4  /  B      {tag[:2]}',17,ON,bold=True)
        self.text(46,92,title,34,INK,bold=True,maxwidth=1040)
        self.text(46,124,subtitle,17,MUTED,maxwidth=1300)
        self.text(1352,47,'SYNTHETIC  ·  合成测试' if synthetic else '阶段 2  ·  已认证',18,OFF if synthetic else ON,'end',True)
        if tag[:2] in ('02','03','06','07','08','09','10','11','12'):
            self.line(1050,88,1085,88,ON,3)
            self.text(1094,94,'on 开通信',15,INK)
            self.line(1196,88,1231,88,OFF,3,True)
            self.text(1241,94,'off 关通信',15,INK)
        self.line(46,h-64,1354,h-64,GRID)
        self.text(46,h-29,caption,16,MUTED,maxwidth=1300)
    def record(self,panel,series,x,val,unit='',lo=None,hi=None,n=None):
        self.data.append([panel,series,x,'NA' if val is None else val,lo,hi,n,unit])
    def panel(self,x,y,w,h,title):
        self.rect(x,y,w,h,PAPER)
        self.text(x+22,y+34,title,19,INK,bold=True,maxwidth=w-44)
        return (x+66,y+62,w-98,h-109)
    def axes(self,box,labels,least=0,top=1,percent=True,ticks=4):
        x,y,w,h=box
        xx=lambda j:x+w*(j/max(len(labels)-1,1) if len(labels)>1 else .5)
        yy=lambda v:y+h*(top-float(v))/(top-least)
        for j in range(ticks+1):
            val=least+(top-least)*j/ticks
            text=f'{val*100:.0f}%' if percent else f'{val:.3g}'
            self.line(x,yy(val),x+w,yy(val),GRID)
            self.text(x-10,yy(val)+5,text,13,MUTED,'end')
        if least<0<top:self.line(x,yy(0),x+w,yy(0),MUTED,1.2)
        for j,label in enumerate(labels):
            self.text(xx(j),y+h+26,label,14,INK,'middle',maxwidth=max(36,w/max(1,len(labels)-1)-2))
        return xx,yy
    def series(self,panel,coords,label,xlabels,values,col,dashed=False,ci=None,n=None,unit='比例',radius=4):
        xx,yy=coords
        last=None
        for j,raw in enumerate(values):
            low,high=ci[j] if ci else (None,None)
            self.record(panel,label,xlabels[j],raw,unit,low,high,n)
            if raw is None:
                last=None
                continue
            x=xx(j);y=yy(raw)
            if last:self.line(*last,x,y,col,2.3,dashed)
            if ci:
                self.line(x,yy(low),x,yy(high),col,1.4)
                for u in [low,high]:self.line(x-5,yy(u),x+5,yy(u),col,1.4)
            self.dot(x,y,radius,col)
            last=(x,y)
    def bars(self,panel,rect,labels,values,depict=pct,colors=None,top=1,n=None,unit='比例'):
        x,y,w,h=rect
        gap=h/len(labels)
        for j,(tag,val) in enumerate(zip(labels,values)):
            v=number(val)
            col=colors[j] if colors else ON
            yy=y+gap*(j+.5)
            self.text(x,yy+5,tag,15,INK,maxwidth=w*.28)
            self.rect(x+w*.3,yy-6,w*.52,12,GRAY)
            if v is not None:
                self.rect(x+w*.3,yy-6,w*.52*max(0,v)/top,12,col)
            self.text(x+w,yy+5,depict(val) if v is not None else 'NA',15,INK,'end')
            self.record(panel,tag,j,val,unit,n=n)
    def csv(self):
        f=io.StringIO(newline='')
        w=csv.writer(f)
        w.writerow(['panel','series','x','value','ci_low','ci_high','denominator','unit','synthetic'])
        for item in self.data:w.writerow(item+[self.synthetic])
        return f.getvalue()

def sample_flow(t,synthetic):
    d=t['screen'];n=d['S']
    a=Sheet('01_flow','筛选与配额','四域按预锁顺序筛题。主样本只纳入原前缀八席均未通过的题。','每格按候选 / 已筛 / 未解 / 入组列数。替补保留真实领域，重测复用原始前缀。',synthetic)
    stages=[('冻结候选',sum(d['candidate'].values())),('完成前缀',n),('合格未解',n-d['solved']),('独立主块',72),('配对重测',12)]
    for j,(name,count) in enumerate(stages):
        x=46+266*j
        a.rect(x,160,240,142,INK if j==3 else PAPER)
        a.text(x+20,200,name,19,'#D4EBEC' if j==3 else MUTED)
        a.text(x+20,270,count,48,PAPER if j==3 else ON,bold=True)
        if j!=4:a.text(x+252,240,'›',24,MUTED,'middle')
        a.record('流程','题数',name,count,'题')
    a.panel(46,326,1308,504,'来源 × 实际领域')
    headers=['领域','PutnamBench','miniF2F Test','FormalMATH','合计']
    for j,h in enumerate(headers):a.text(180+j*260,421,h,17,MUTED,'middle',True)
    for i,dname in enumerate([*DOM,'sum']):
        y=464+i*62
        if i%2==0:a.rect(62,y-28,1274,48,GRAY)
        a.text(180,y+3,('代数','数论','组合','分析','合计')[i],18,INK,'middle',True)
        for j,sname in enumerate([*SOURCES,'sum']):
            counts=[]
            for part in ('candidate','screened','unsolved','enrolled'):
                value=sum(v for k,v in d[part].items() if (dname=='sum' or k.startswith(dname+'/')) and (sname=='sum' or k.endswith('/'+sname)))
                counts.append(str(value))
                a.record(part,sname,dname,value,'题')
            a.text(440+j*260,y+3,' / '.join(counts),17,INK,'middle')
    a.text(72,795,f"实际配额偏离 {d['deviations']} 题    ·    前缀已解 {d['solved']} 题    ·    额外购买前缀 0",17,ON)
    a.record('配额','跨域替补','72',d['deviations'],'题')
    return a

def fixed(t,synthetic):
    f=t['arms']
    a=Sheet('02_fixed','固定机会下的整题解出率','每臂 72 道独立题，每题 12 席。误差棒为按实际领域整题重抽 20,000 次的 95% 百分位区间。','横轴 k 为清除的私有席数。下方两图分别以题、席为单位，点径随 k 增大。缺失 0。',synthetic)
    chart=a.axes(a.panel(46,150,1308,322,'主结果  ·  每题等权，首胜后仍跑满'),list(range(5)))
    for c,color in [('on',ON),('off',OFF)]:
        z=[f[c+str(k)] for k in range(5)]
        a.series('解题率',chart,c,range(5),[x['rate'] for x in z],color,c=='off',[x['ci'] for x in z],72)
    for m,(field,title,denom) in enumerate([('cumulative','轮末累计解题率  ·  N = 72',72),('seat_success','当轮成功席率  ·  N = 288',288)]):
        x=46+m*666
        upper=max(.05,min(1,math.ceil(20*max(max(v[field]) for v in f.values())/denom)/20))
        g=a.axes(a.panel(x,492,642,346,title),['轮 3','轮 4','轮 5'],top=upper)
        for j,arm in enumerate(ARMS):
            c=ON if j<5 else OFF
            a.series(field,g,arm,[3,4,5],[n/denom for n in f[arm][field]],c,j>=5,n=denom,radius=j%5+2)
    return a

def matrix(t,synthetic):
    a=Sheet('03_matrix','同题十臂胜负矩阵','每行一题，按槽号排列。色块为已解，浅灰为未解，右列为胜臂数。深色分隔线标记两波。','0/10、1–9/10 和 10/10 均按主块定义。分歧不直接等同于干预收益。N = 72，缺失 0。',synthetic,1260)
    a.panel(46,152,790,1020,'主块  ·  72 × 10')
    for j,arm in enumerate(ARMS):
        a.text(173+59*j,224,arm,15,ON if j<5 else OFF,'middle',True)
    for j,z in enumerate(t['rows']):
        y=238+12.55*j
        a.text(114,y+10,f"{z['slot']:02}",11,MUTED,'end')
        for g,b in enumerate(z['y']):
            a.rect(146+59*g,y,55,10.5,(ON if g<5 else OFF) if b else GRAY)
            a.record('主块',ARMS[g],z['slot'],b,'Y')
        a.text(786,y+10,z['wins'],11,INK,'end')
        if j==35:a.line(73,y+11.5,805,y+11.5,INK,2)
    a.panel(860,152,494,640,'胜臂数分布  ·  题数')
    a.bars('频数',(890,222,426,529),[f'{j}/10' for j in range(11)],t['histogram'],str,top=max(t['histogram']),unit='题')
    h=t['histogram']
    a.panel(860,815,494,357,'三类结果')
    a.bars('类型',(890,890,426,240),['全败','分歧','全解'],[h[0],sum(h[1:10]),h[10]],str,[MUTED,PURPLE,GREEN],72,72,'题')
    return a

def contrasts(t,synthetic):
    a=Sheet('04_contrasts','半清对两端的整题配对比较','预注册主检验只比较 on2 对 on0、on4。行表示 on2，列表示相应端点。N = 72，缺失 0。','单侧精确 McNemar，交并检验取两个 p 的较大者。底部为描述性流向，位序依次是 on0、on2、on4。',synthetic)
    for j,arm in enumerate(('on0','on4')):
        x=46+666*j
        pair=t['pairs']['on2-'+arm]
        a.panel(x,150,642,397,'on2  ×  '+arm)
        a.text(x+315,235,arm+' 败',16,MUTED,'middle')
        a.text(x+490,235,arm+' 胜',16,MUTED,'middle')
        for g,count in enumerate(pair['cells']):
            iy,ix=divmod(g,2)
            xx=x+230+175*ix;yy=249+93*iy
            if ix==0:a.text(x+64,yy+51,'on2 '+('胜' if iy else '败'),18,INK)
            a.rect(xx,yy,166,84,[GRAY,OFF,ON,GRAY][g])
            a.text(xx+83,yy+53,count,30,PAPER if g in (1,2) else INK,'middle',True)
            a.record('四格',arm,f'{g:02b}',count,'题',n=72)
        a.text(x+32,469,f"救回 {pair['b']}    丢失 {pair['d']}    不一致对 {pair['m']}    单侧 p = {float(pair['p']):.5g}",17,INK)
        a.text(x+32,508,'差值 '+pct(pair['effect'])+'     95% CI   '+ ' 至 '.join(map(pct,pair['ci'])),16,MUTED)
        a.record('配对差',arm,'on2',pair['effect'],'比例',*pair['ci'],72)
    a.panel(46,568,1308,265,f"主检验 p = {float(t['iut']['p']):.6g}    ·    "+('通过' if t['iut']['passed'] else '未通过'))
    for j,(name,slots) in enumerate(sorted(t['flow']['on2'].items())):
        x=78+j*159
        c=ON if name in ('010','011','110') else (OFF if name in ('001','100','101') else MUTED)
        a.text(x+57,658,name,17,c,'middle',True)
        a.rect(x+7,681,100,74,GRAY)
        a.text(x+57,729,len(slots),28,c,'middle',True)
        a.record('三端流向','on2',name,len(slots),'题',n=72)
    a.text(76,799,'010 同时救回两端    ·    101 同时丢失两端    ·    0 为败，1 为胜',16,MUTED)
    return a

def forest(t,synthetic):
    a=Sheet('05_gamma','通信差与六项交互','左图为同一 k 下 on 减 off。右图为该通信差再减端点通信差。单位为比例差，N = 72。','95% 区间为未校正的整题分层百分位区间。六个 Γ 的双侧中心化重抽 p 做 Holm 校正，退化项记 p = 1。',synthetic)
    for j in range(2):
        x=46+666*j
        title='同档通信差 Δ' if j==0 else '交互 Γ  ·  校正 p'
        a.panel(x,153,642,678,title)
        items=[(f'k = {k}',t['pairs'][f'on{k}-off{k}']) for k in range(5)] if j==0 else [('Γ'+k,t['gamma'][k]) for k in sorted(t['gamma'])]
        bound=max(.1,math.ceil(max(abs(float(u)) for _,z in items for u in z['ci']+[z.get('estimate',z.get('effect'))])*10)/10)
        middle=x+317
        pos=lambda val:middle+174*float(val)/bound
        for g in range(-2,3):
            val=g*bound/2
            a.line(pos(val),234,pos(val),747,GRID if g else MUTED,1.2)
            a.text(pos(val),778,pct(val),14,MUTED,'middle')
        for idx,(label,row) in enumerate(items):
            y=268+82*idx
            val=row['estimate'] if j else row['effect']
            ci=row['ci']
            col=PURPLE if j else ON
            a.text(x+29,y+4,label,18,INK,bold=True)
            a.text(x+29,y+29,pct(val),14,MUTED)
            a.line(pos(ci[0]),y,pos(ci[1]),y,col,3)
            a.dot(pos(val),y,6,col)
            desc=('退化' if row['degenerate'] else f"{float(row['adjusted']):.4f}") if j else f"+{row['b']} / −{row['d']}"
            a.text(x+606,y+5,desc,15,col,'end')
            a.record(title,label,'差',val,'比例差',*ci,72)
            if j:
                for f in ('p','adjusted','degenerate'):a.record(title,label,f,row[f],'检验')
    return a

def censor(t,synthetic,path):
    title='仅后缀增量' if path=='suffix' else '含一次原前缀'
    a=Sheet(('06' if path=='suffix' else '07')+'_thresholds','实耗预算曲线  ·  '+title,
        '每个阈值以完整轨迹回放。横轴按预锁档位等距排列，单位为 token。每色五条曲线按 k = 0–4 由小到大标点。',
        '固定分母 72。单席口径要求前轮全部可用，累计口径首次越界即停。事后删失不预测改变限额后的回答。',synthetic,1190)
    for row,method in enumerate(['seat','arm','round']):
        for col,field in enumerate(['output','total']):
            name=['单席','累计至获胜席','累计至获胜轮'][row]+' · '+field
            tab=t['truncation']
            def points(arm):return tab['/'.join([arm,path,field,method])]
            grid=['不限' if x['limit'] is None else str(x['limit']) for x in points('on0')]
            missing=max(u['unknown'] for arm in ARMS for u in points(arm))
            coords=a.axes(a.panel(46+666*col,148+322*row,642,302,name+f'    缺失 ≤ {missing}'),grid)
            for j,arm in enumerate(ARMS):
                a.series(name,coords,arm,grid,[x['rate'] for x in points(arm)],ON if j<5 else OFF,j>=5,n=72,radius=2+j%5)
    return a

def efficiency(t,synthetic):
    a=Sheet('08_efficiency','解题效率与成本前沿','横轴为 72 题累计实耗（百万 token），纵轴为每十万 token 解题数。点旁数字为 k。','紫色折线连接未被同时更低成本与更高效率支配的点。区间按领域分层整题重抽 20,000 次，95% 百分位。缺失 0。',synthetic)
    for row,path in enumerate(['suffix','deployment']):
        for col,axis in enumerate(['output','total']):
            field=axis
            series=[t['efficiency'][arm+'/'+path][axis] for arm in ARMS]
            xmax=max(x['cost'] for x in series)
            xmin=min(x['cost'] for x in series)
            w=max(1,xmax-xmin)
            top=max(.001,max(float(x['ci'][1]) for x in series)*1.15)
            left=max(0,xmin-w*.12);right=xmax+w*.12
            name=('后缀' if row==0 else '含前缀')+' · '+field
            box=a.panel(46+666*col,152+345*row,642,327,name)
            xx,yy=a.axes(box,[f'{(left+j*(right-left)/4)/1e6:.3f}' for j in range(5)],0,top,False)
            def project(cost):return xx(4*(cost-left)/(right-left))
            front=[];best=-1
            for x in sorted(series,key=lambda v:(v['cost'],-float(v['per100k']))):
                y=float(x['per100k'])
                if y<=best:continue
                if front:a.line(*front[-1],project(x['cost']),yy(y),PURPLE,1.8,True)
                best=y;front.append((project(x['cost']),yy(y)))
            for j,x in enumerate(series):
                c=ON if j<5 else OFF
                pos=project(x['cost']);level=yy(x['per100k'])
                a.line(pos,yy(x['ci'][0]),pos,yy(x['ci'][1]),c,1.2)
                a.dot(pos,level,5,c)
                a.text(pos+7,level+(-6 if j<5 else 15),j%5,13,c,bold=True)
                a.record(name,ARMS[j],x['cost'],x['per100k'],'题/十万 token',*x['ci'],72)
    return a

def deployment(t,synthetic):
    a=Sheet('09_deployment','首胜轮即停的部署反事实','真实实验所有臂均跑满。以下按整轮付费，比较每个臂的独立部署路径。横轴为臂，成本单位为千 token。',
        '每臂 72 道题，失败题付满 12 个后缀席。串行与在途敏感性另列底表。缓存是输入子集，推理是输出子集。',synthetic,1110)
    for j,label in enumerate(['total','output']):
        field=label+'_tokens'
        name='后缀 '+label+'  ·  深色为首胜轮成本，浅色为可省'
        box=a.panel(46+666*j,150,642,351,name)
        book=[t['savings'][arm+'/suffix'] for arm in ARMS]
        xx,yy=a.axes(box,ARMS,0,max(z['full'][field] for z in book)*1.12/1000,False)
        for i,z in enumerate(book):
            full=z['full'][field]/1000;early=z['round'][field]/1000
            col=ON if i<5 else OFF
            a.rect(xx(i)-14,yy(full),28,yy(0)-yy(full),GRID)
            a.rect(xx(i)-14,yy(early),28,yy(0)-yy(early),col)
            a.text(xx(i),yy(full)-6,pct(z['round']['save_'+field]),11,MUTED,'middle')
            for path in ['suffix','deployment']:
                for measure,v in t['savings'][ARMS[i]+'/'+path].items():
                    a.record(path+'/'+label,ARMS[i],measure,v[field],'token',n=72)
    a.panel(46,521,642,489,'首胜轮分布  ·  第 3、4、5 轮及未解')
    a.panel(712,521,642,489,'缓存 / 输入与推理 / 输出  ·  后缀')
    for i,arm in enumerate(ARMS):
        y=601+39*i
        a.text(75,y,arm,16,ON if i<5 else OFF,bold=True)
        x=147
        entry=t['arms'][arm]
        for j,v in enumerate(entry['first_round']+[72-entry['wins']]):
            width=490*v/72
            a.rect(x,y-17,width,21,[ON,PURPLE,GOLD,GRID][j])
            if width>25:a.text(x+width/2,y-2,v,13,PAPER if j<3 else INK,'middle')
            x+=width
            a.record('首胜轮',arm,['3','4','5','未解'][j],v,'题',n=72)
        a.text(742,y,arm,16,ON if i<5 else OFF)
        for j,metric in enumerate(('cached','reasoning')):
            val=t['efficiency'][arm+'/suffix'][metric];x=820+j*254
            a.rect(x,y-13,165,12,GRAY)
            if val is not None:a.rect(x,y-13,165*float(val),12,ON if j==0 else PURPLE)
            a.text(x+230,y,pct(val),14,INK,'end')
            a.record('占比',arm,metric,val,'比例')
    return a

def spill(t,synthetic):
    a=Sheet('10_spillover','同席溢出与重置席表现  ·  探索性','每题先在相应席集合内取平均，再对 72 题等权。纵轴为对同题、同通信、同席 k = 0 的通过率差。','紫线为 on 减 off。轮 3 尚无新增同伴卡，用作负对照。k = 4 无未重置席，记 NA。图中差异只描述可见轨迹。',synthetic)
    for x,state in enumerate(['kept','reset']):
        for r,label in enumerate(['3','4-5','all']):
            name=('未重置' if state=='kept' else '重置')+'席 · '+('三轮合计' if label=='all' else '轮 '+label)
            series=[t['spill'][f'{k}/{state}/{label}'] for k in range(1,5)]
            bound=max(.02,1.12*max(abs(float(z[key] or 0)) for z in series for key in ('on','off','contrast')))
            pos=a.axes(a.panel(46+666*x,148+230*r,642,214,name),['k1','k2','k3','k4'], -bound,bound,ticks=2)
            for j,key in enumerate(['on','off','contrast']):
                a.series(name,pos,key,[1,2,3,4],[z[key] for z in series],[ON,OFF,PURPLE][j],j==1,n=72)
            if state=='kept':a.text(pos[0](3),pos[1](0)-9,'NA',13,MUTED,'middle')
    return a

def mechanism(t,synthetic):
    a=Sheet('11_mechanisms','可见知识与策略延续  ·  探索性','结构层按有资格的 FACT 计，利用层按可见机会计。策略指标按同一席相邻轮有效配对计，缺失留空。','策略一致性和重推只作可观测代理。底表列出覆盖数、词面与内核依赖、直接与传递利用率。',synthetic,1060)
    a.panel(46,151,1308,372,'知识来源  ·  保留 / 可见后利用（%）')
    for i,arm in enumerate(ARMS):a.text(321+i*101,239,arm,16,ON if i<5 else OFF,'middle',True)
    for j,(key,label) in enumerate([('private','前缀私有'),('C0','旧公共板'),('new','新增卡')]):
        a.text(74,300+j*82,label,18,INK,bold=True)
        for i,arm in enumerate(ARMS):
            row=t['knowledge'][arm+'/'+key]
            for field,v in row.items():a.record('知识/'+key,arm,field,v,'计数或比例',n=row['eligible'])
            for k,field in enumerate(('retention','use')):
                val=row[field]
                xx=276+i*101;yy=268+j*82+k*29
                a.rect(xx,yy,90,27,GRAY)
                if val is not None:a.rect(xx,yy,float(val)*90,27,'#BFE5DF' if k==0 else '#D9D2EC')
                a.text(xx+45,yy+19,pct(val),14,MUTED if val is None else INK,'middle')
    for i,(field,label) in enumerate([('first','首 tactic 一致率'),('jaccard','tactic 集 Jaccard'),('error','错误签名复现率'),('action','动作重复率')]):
        left=46+(i%2)*666;top=543+(i//2)*219
        g=a.axes(a.panel(left,top,642,200,label+'  ·  实点保留，方点重置'),['2→3','3→4','4→5'],ticks=2)
        for c,col in [('on',ON),('off',OFF)]:
            for state in ('kept','reset'):
                prev=None
                for j,edge in enumerate(('2-3','3-4','4-5')):
                    series=[d[field] for tag,d in t['strategy'].items() if tag.startswith(c) and tag.endswith('/'+state+'/'+edge)]
                    count=sum(u['n'] for u in series)
                    value=ratio2(sum(float(u['mean'] or 0)*u['n'] for u in series),count)
                    a.record(label,c+'/'+state,edge,value,'比例',n=count)
                    if value is None:prev=None;continue
                    x=g[0](j);y=g[1](value)
                    if prev:a.line(*prev,x,y,col,1.6,c=='off')
                    if state=='kept':a.dot(x,y,4,col)
                    else:a.rect(x-4,y-4,8,8,col)
                    prev=x,y
    return a

def replication(t,synthetic):
    d=t['repeat']
    a=Sheet('12_repeat','同前缀重测的稳定性  ·  探索性',
        f"12 个配对块。十位结果完全相同 {pct(d['complete_match'])}，总体翻转 {pct(d['all_flip'])}。浅灰为一致，青色为 0→1，橙色为 1→0。",
        '每臂分母 12，120 对只用于总体描述。底表的 95% 区间按 12 道题整块重抽，跨周、缓存和版本均可能影响稳定性。',synthetic)
    a.panel(46,150,800,521,'重测翻转矩阵  ·  原槽号与 Hamming 距离')
    a.panel(866,150,488,521,'逐臂翻转率')
    for j,arm in enumerate(ARMS):
        a.text(171+j*59,228,arm,14,ON if j<5 else OFF,'middle',True)
        rec=d['arms'][arm]
        a.record('翻转率',arm,'12',rec['flip'],'比例',*rec['ci'],12)
    for j,row in enumerate(d['details']):
        y=246+j*33
        a.text(72,y+18,f"{row['slot']:02} / W{row['wave']}",14,MUTED)
        for g,val in enumerate(row['changes']):
            a.rect(144+g*59,y,52,25,ON if val>0 else (OFF if val<0 else GRAY))
            a.record('矩阵',ARMS[g],row['slot'],val,'变化')
        a.text(796,y+18,row['hamming'],16,INK,'end')
    a.bars('翻转',(896,209,419,427),ARMS,[d['arms'][a]['flip'] for a in ARMS],colors=[ON]*5+[OFF]*5,n=12)
    a.panel(46,687,1308,147,'类别迁移  ·  行为主测，列为重测')
    names=['全败','分歧','全解']
    for i,x in enumerate(('dead','mixed','all')):
        for j,y in enumerate(('dead','mixed','all')):
            val=d['moves'].get(x+'>'+y,0)
            a.text(81+418*j,750+i*29,names[i]+'  →  '+names[j]+f'    {val} 题',16,INK)
            a.record('迁移',x,y,val,'题',n=12)
    return a

def sensitivity(t,synthetic):
    a=Sheet('13_sensitivity','分组效应与实际角色分布  ·  探索性','分组内成对比较，端点用形状和颜色区分。严格配额表示实际领域与预定领域一致。','来源、领域和波次是描述性分层。跨周差别混有题目组成与版本因素。角色表计每个槽一次，on/off 共用。',synthetic)
    a.panel(46,150,790,680,'主比较的组内差值  ·  圆点对 on0，方点对 on4')
    vals=t['sensitivity']
    bound=max(.05,1.12*max(abs(float(y)) for x in vals.values() for y in x['primary']))
    xx=lambda y:563+209*float(y)/bound
    for j in range(-2,3):
        x=j*bound/2
        a.line(xx(x),227,xx(x),747,MUTED if j==0 else GRID)
        a.text(xx(x),787,pct(x),14,MUTED,'middle')
    for idx,(name,entry) in enumerate(sorted(vals.items())):
        y=250+idx*490/max(1,len(vals)-1)
        a.text(68,y+4,name+'   n='+str(entry['n']),14,INK,maxwidth=267)
        a.dot(xx(entry['primary'][0]),y-4,5,ON)
        a.rect(xx(entry['primary'][1])-4,y+1,8,8,PURPLE)
        for j,base in enumerate(['on0','on4']):a.record('分组',name,base,entry['primary'][j],'比例差',n=entry['n'])
    a.panel(858,150,496,680,'按角色统计实际清除次数')
    counts=t['operations']['clearances']
    for j,g in enumerate(('primary','repeat')):
        yy=222+288*j
        for col,value in enumerate(['主' if not j else '重测','R1','R2','R3','R4']):
            a.text(916+91*col,yy,value,16,MUTED,'middle',True)
        for k in range(5):
            a.text(916,yy+44*(k+1),f'k{k}',16,INK,'middle')
            for col,v in enumerate(counts[g+str(k)]):
                a.text(1007+91*col,yy+44*(k+1),v,17,ON,'middle')
                a.record('角色/'+g,'R'+str(col+1),k,v,'次')
    return a

def engineering(t,synthetic):
    d=t['operations']
    a=Sheet('14_operations','派发与额度时间线','每窗分段，横轴为墙钟小时。青色实线和橙色虚线依次对应标题中两项，额度单位为 %。','在途峰值按起止事件复算。分钟吞吐只计已交付正式席。额度是账户观测，不能从 token 推算。',synthetic,1200)
    bywindow=defaultdict(list)
    require(len(d['sample_limits'])==len(d['samples']),'missing historical quota limits')
    for (stamp,reset,used,base,mode,wave,stop,count),(delta,absolute) in zip(d['samples'],d['sample_limits']):
        cap=min(absolute,float(base)+delta)
        bywindow[reset].append((timestamp(stamp),used,base,mode,stop,count,cap))
    segments=list(bywindow.items())
    for j,(reset,samples) in enumerate(segments):
        time0=samples[0][0];mode=samples[0][3]
        left=46+j*(1328/len(segments))
        width=1328/len(segments)-20
        start=segments[j-1][1][-1][0] if j else 0
        last=segments[j+1][1][0][0] if j+1<len(segments) else float('inf')
        ops=[v for v in d['traffic'] if start<timestamp(v[0])<last and timestamp(v[0])<reset]
        if not ops:continue
        t0=timestamp(ops[0][0]);t1=max(timestamp(v[1]) for v in ops)
        events=[];thru=Counter();q=Counter();errs=Counter();retry=Counter()
        for begin,end,kind,status,cap,lean,wait,delay,mode0,wave in ops:
            l=timestamp(begin);r=timestamp(end)
            events.extend([(l,1),(r,-1)])
            m=int((r-t0)//60)
            if kind=='seat' and status=='delivered':thru[m]+=1
            q[m]=max(q[m],lean or 0)
            if delay:errs[m]+=1;retry[m]+=float(delay)
        active=0;limit=Counter()
        for stamp,change in sorted(events):
            active+=change
            m=int((stamp-t0)//60);limit[m]=max(active,limit[m])
        num=max(1,int((t1-t0)//60)+1)
        labels=[f'{num/60*k/4:.2f} h' for k in range(5)]
        for h,(name,values,unit) in enumerate([('在途峰值 / Lean 等待和执行',[limit,q],'进程或任务'),
                ('完成席数 / 429 次数',[thru,errs],'次/分')]):
            axes=a.axes(a.panel(left,150+325*h,width,305,mode+'  ·  '+name),labels,0,max(1,max(map(max,[v.values() or [0] for v in values if v])))*1.1,False)
            for pos,v in enumerate(values):
                prev=None
                for minute in range(num):
                    x=axes[0](minute*4/num);y=axes[1](v[minute])
                    if prev:a.line(*prev,x,y,ON if not pos else OFF,1.3,bool(pos))
                    prev=(x,y)
                    a.record(mode+'/'+name,name.split(' / ')[pos],minute,v[minute],unit)
        for m,v in retry.items():a.record(mode,'429 冷却',m,v,'秒')
        cap=max(z[-1] for z in samples)
        axes=a.axes(a.panel(left,800,width,306,mode+'  ·  周占用与硬停线'),labels,0,min(100,max(cap, max(float(x[1]) for x in samples))+5),False)
        prior=None
        last_x=axes[0](0);last_cap=samples[0][-1]
        for stamp,value,base,mode,reason,count,cap in samples:
            x=axes[0]((stamp-t0)/(num*60)*4);y=axes[1](value)
            a.line(last_x,axes[1](last_cap),x,axes[1](last_cap),OFF,2,True)
            if last_cap!=cap:a.line(x,axes[1](last_cap),x,axes[1](cap),OFF,2,True)
            last_x,last_cap=x,cap
            if prior:a.line(*prior,x,y,ON,2)
            a.dot(x,y,3 if not reason else 6,ON if not reason else OFF)
            prior=x,y
            a.record(mode,'周占用',iso(stamp),value,'%',n=count)
            a.record(mode,'停线',iso(stamp),cap,'%')
        a.line(last_x,axes[1](last_cap),axes[0](4),axes[1](last_cap),OFF,2,True)
    return a

def quality(t,synthetic):
    d=t['operations']
    attempts=d['books']['physical']
    title=f"物理尝试 {attempts['attempts']} 次，已知 token {attempts.get('total_tokens',0):,}，用量未知 {attempts.get('unknown',0)} 次。"
    a=Sheet('15_audit','验真、失败类型与费用覆盖',title,'成功事件全部重验。前缀整题全部复核，其余失败分层抽审。未知截断与已知未截断分列。',synthetic)
    a.panel(46,150,644,670,'正式席整题验真分类')
    errors=d['errors']
    labels=sorted(errors)
    a.bars('整题分类',(84,230,560,541),labels,[errors[g] for g in labels],str,top=max(errors.values()),unit='席')
    a.panel(712,150,642,336,'重编 / 复查覆盖率')
    for j,kind in enumerate(('full','lemma')):
        v=d['verified'].get(kind,0);total=d['population'].get(kind,0)
        a.text(749,252+j*108,'整题' if not j else 'FACT',17,INK)
        a.text(1307,252+j*108,f'{v} / {total}',17,ON,'end')
        a.rect(748,271+j*108,560,18,GRAY)
        a.rect(748,271+j*108,560*v/max(1,total),18,ON)
        a.record('重验',kind,'覆盖',v,'事件',n=total)
    a.panel(712,505,642,315,'截断标记覆盖')
    a.bars('截断',(748,576,556,204),['截断','未截断','未知'],[d['truncation'].get(x,0) for x in ('True','False','None')],
           str,[OFF,ON,MUTED],t['screen']['S']*8+10080,unit='席')
    return a

def charts(t,synthetic):
    for fn in [sample_flow,fixed,matrix,contrasts,forest]:yield fn(t,synthetic)
    for path in ('suffix','deployment'):yield censor(t,synthetic,path)
    for fn in [efficiency,deployment,spill,mechanism,replication,sensitivity,engineering,quality]:yield fn(t,synthetic)
