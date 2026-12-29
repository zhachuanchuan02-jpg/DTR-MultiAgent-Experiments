"""Observed windows only. No token proxy or implicit budget reset."""
from common import *
from decimal import Decimal as D

EARLY_NEW_RESET=1798321789
EARLY_SAMPLE_SHA='01da1af8f61ea4a07cedf7e4574a9e038aae61a9a09df10a69d17d5f6a7a6568'

def early_history(history):
    return len(history)>=127 and sha(history[126])==EARLY_SAMPLE_SHA

def check_sample(x,rc):
    stamp=timestamp(x['utc'])
    require(rc['ok'] and rc['thread']==x['thread'] and x['key']==rc['key'] and
            timestamp(rc['started'])-.002<=stamp<=timestamp(rc['ended'])+.002 and
            x['china']==iso(stamp,CN) and x['window_minutes']==10080,'unpaired heartbeat',Budget)
    require(type(x['short'])==list,'short windows',Budget)
    for z in [x]+x['short']:
        require(type(z['window_minutes'])==int and 0<z['window_minutes']<=(10080 if z is x else 10079)
            and digits(z['used_percent']) and 0<=z['used_percent']<=100 and
            digits(z['resets_at']) and stamp<z['resets_at']<=stamp+z['window_minutes']*60+120,'invalid or stale quota',Budget)

def limits(mode,x):
    return OLD_WAVE2 if mode=='wave2' and x['resets_at']==PREVIOUS_RESET else LIMITS[mode]

def headroom(mode,base,last):
    net,cap=limits(mode,last)
    used=D(str(last['used_percent']))
    return min(D(net)+D(str(base['used_percent']))-used,D(cap)-used)

def assess(mode,x,history,remaining,start,old_reset,exception=False,prerun=False):
    own=[r for r in history if r['mode']==mode]
    previous=own[-1]['sample'] if own else None
    same=[r['sample'] for r in own if r['sample']['resets_at']==x['resets_at']]
    base=same[0] if same else x
    t=timestamp(x['utc'])
    why=''
    anchored=mode=='wave2' and early_history(history)
    early=anchored and old_reset==PREVIOUS_RESET and x['resets_at']==EARLY_NEW_RESET
    transition=(mode=='wave2' and start and not prerun and previous and
                previous['resets_at']==old_reset==PREVIOUS_RESET and t>=old_reset and x['resets_at']>old_reset)
    if anchored and (prerun or not early):
        why='new window not verified'
    elif prerun and not (mode=='wave2' and x['resets_at']==old_reset==PREVIOUS_RESET and t<old_reset):
        why='old window not verified'
    elif previous and (t<=timestamp(previous['utc']) or
        (previous['resets_at']!=x['resets_at'] and not transition and not (exception and start and mode=='wave1' and t>=previous['resets_at'] and x['resets_at']>previous['resets_at']))):
        why='unexpected window or time'
    elif previous and same and x['used_percent']<previous['used_percent']:why='same-window decrease'
    elif mode=='wave2' and not prerun and (not old_reset or (t<old_reset and not early) or x['resets_at']<=old_reset):why='new window not verified'
    elif mode=='all' and not own and (t<PREVIOUS_RESET or x['resets_at']<=PREVIOUS_RESET or x['used_percent']>5):why='fresh full window required'
    elif mode=='wave1' and not own and (x['resets_at']!=PREVIOUS_RESET or t>=PREVIOUS_RESET):why='original wave1 window required'
    net,cap=limits(mode,x)
    available=headroom(mode,base,x)
    if not why:
        if x['used_percent']>=cap:why='absolute weekly limit'
        elif D(str(x['used_percent']))-D(str(base['used_percent']))>=D(net):why='net weekly limit'
        elif any(z['used_percent']>=100 for z in x['short']):why='short window exhausted'
        elif available<=1:why='1 pp safety reserve'
        elif start and not prerun and available<D(5)*remaining/D(880)+2:why='forecast plus 2 pp unavailable'
        elif x['resets_at']-t<=790:why='reset too close'
    return base,why

def budget_view(records):
    windows={}
    for record in records:
        x=record['sample']
        ref=str(x['resets_at'])
        if ref not in windows:
            windows[ref]=dict(start=x['used_percent'],begin=x['utc'],modes=[])
        w=windows[ref]
        if record['mode'] not in w['modes']:w['modes'].append(record['mode'])
        w.update(end=x['used_percent'],last=x['utc'],delta_pp=float(D(str(x['used_percent']))-D(str(w['start']))),
            remaining_pct=round(100-x['used_percent'],6))
    return dict(windows=windows,observed_pp=sum(D(str(x['delta_pp'])) for x in windows.values()).__str__())

def validate_authorization(s,mode,old,stamp,plan_sha):
    if mode!='wave1' or not old or stamp<old:return False
    k=f'quota/approved-wave1-{int(old)}.json'
    require(s.has(k),'unfinished wave1 needs explicit new-window consent',Budget)
    a=s.get(k)
    require(a==dict(plan_sha=plan_sha,expired=old,action='continue unfinished wave1 only',
            delta=43,cap=68,approved_by_user=True),'invalid exception record',Amendment)
    return True

class Control:
    """Global gate. Restore rate state by replaying end times and healthy samples."""
    def __init__(self):
        self.level=0;self.consecutive=0;self.failures=0;self.healthy=0
        self.until=0;self.dirty=False;self.peak=0
    def capacity(self,near):
        return min((16,12,8)[self.level],8 if near else 16)
    def lanes(self,near):
        return 2 if near or self.level==2 else 4
    def record(self,rc):
        if rc['retryable'] or (rc['ok'] and rc['throttle']):
            self.consecutive+=1
            # Recovered turns reduce pressure but never consume a retry or trip the breaker.
            self.failures=self.failures+1 if rc['retryable'] else 0
            self.dirty=True
            self.healthy=0
            self.level=max(self.level,min(self.consecutive,2))
            n=int(rc['key'].rsplit('-a',1)[1])
            jitter=int(H('cooldown',rc['key'])[:4],16)/65535*2
            delay=max(rc['retry_after'],(15,30,60)[min(2,max(n,self.consecutive-1))]+jitter)
            self.until=max(self.until,timestamp(rc['ended'])+delay)
            if rc['retryable']:
                require(n<3 and self.failures<=3,'429 retry limit '+rc['key'],Budget)
        elif rc['ok']:
            self.consecutive=self.failures=0
    def checkpoint(self):
        self.healthy=0 if self.dirty else self.healthy+1
        if self.healthy>=2:
            self.level=max(0,self.level-1)
            self.healthy=0
        self.dirty=False
