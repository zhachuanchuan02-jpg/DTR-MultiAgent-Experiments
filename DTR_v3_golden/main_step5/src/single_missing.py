"""One already authorized unresolved seat. Uses the same immutable transport, payload,
clock, budget and atomic receipt. No retry loops or extra model probes. The only
additional diagnostic is an allow-list of public status categories on HTTP failure.
"""
from common import *
import urllib.request as ur, urllib.error as ue, fcntl
from unittest.mock import patch
import engine_cooldown as engine,ledger_receipts as ledger
from edge import verify as reviewed
class One(engine.Guard):
    tried=False
    def issue(self,q,a,r,requests):
        require(not self.tried and (q['id'],a,r)==('M153','rep_on4',5),'one missing seat only')
        self.tried=True
        got=self.db.execute("select i,status,reqsha from seats where p='M153' and arm='rep_on4' and r=5").fetchall()
        require(sorted(v['i'] for v in got if v['status']=='ok')==[1,2,4] and all(v['reqsha']==sha(requests[v['i']-1]) for v in got),'request or quota mismatch')
        return super().issue(q,a,r,requests)
def classify(raw,code,headers):
    words={'expired':r'expir|过期|到期|失效','invalid':r'invalid|无效','suspended':r'suspend|revok|blocked|disabled|disable|forbid|封停|禁用|冻结|封禁|停用|撤销',
      'access':r'permission|entitle|unauthor|denied|无权限|访问权限|未开通|未授权|没有权限|不允许','funds':r'balance|debit|insufficient|credit|billing|fund|余额|欠费|账单',
      'budget':r'quota|budget|allowance|spend|usage.limit|额度|配额|上限|预算|用尽','daily':r'daily|day.limit|tomorrow|每天|每日|当日|单日|明天|次日',
      'capacity':r'capacity|overload|busy|tempora|congest|traffic|高峰|拥堵|繁忙|稍后','rate':r'rate.?limit|request.limit|retry|frequency|rpm|tpm|concurrent|限流|频率|频繁|并发|请求过多',
      'policy':r'policy|safety|content|unsafe|abuse|violation|内容|合规|违规|风控','region':r'country|region|geograph|地区|区域',
      'service':r'unavailable|not.support|no.available|downstream|upstream|不可用|未开放|不支持|暂未|维护','project':r'project|research|stepthesis|科研|课题|项目',
      'model':r'model|模型','account':r'account|用户|账户|帐号|账号','identity':r'api.?key|credential|密钥|令牌|身份','restricted_hours':r'time.slot|off.peak|时段|开放时间|调用时间|service.time|operating.hours',
      'html':r'<!doctype|<html','firewall':r'cloudflare|waf|firewall|access denied|风控拦截|访问受限|机器人检测'}
    txt=raw.decode('utf8','replace').lower()
    try:
        data=json.loads(txt)
        fields=[key for key in ('error','message','code','msg','detail','type','status') if key in data]
        if isinstance(data.get('error'),dict):fields+=['error.'+key for key in ('message','code','type','status','detail') if key in data['error']]
        txt=json.dumps(data,ensure_ascii=False)
    except Exception:fields=[]
    retry=headers.get('Retry-After','')
    return dict(at=utctime(),status=code,flags=sorted(k for k,v in words.items() if re.search(v,txt,re.I)),format=fields,
        retry_after_seconds=int(retry) if re.fullmatch(r'\d{1,7}',retry) else None,
        hours=sorted(set(re.findall(r'(?<!\d)(?:[01]\d|2[0-3]):[0-5]\d(?!\d)',txt)))[:4])
def run():
    ledger.boundary()
    engine.validate()
    lock=read(EV/'one_seat_policy.json')
    require(lock['source']==fhash(Path(__file__)) and lock['guard']==fhash(Path(ledger.__file__)),'unbound single attempt')
    d=dbopen();m=read(EV/'gateway_22311.json')
    require(d.execute('select max(id) from seats').fetchone()[0]==m['frozen_as_of']==22311 and m['ids'][-1]==22311,'one-off only')
    reviewed(d,rows(LOG/'cost.jsonl'),False)
    require(seconds(m['denials'][-1]['end'],utctime())>=600,'minimum cool-down')
    d.close()
    events=[];open_url=ur.OpenerDirector.open
    def note(opener,req,*args,**kw):
        try:return open_url(opener,req,*args,**kw)
        except ue.HTTPError as exc:
            if isinstance(req,ur.Request) and req.full_url==ledger.CHAT and req.get_method()=='POST':
                try:
                    event=classify(exc.read(16384),exc.code,exc.headers)
                    append(LOG/'http_categories.jsonl',event);events.append(event)
                except Exception:pass
            raise
    with (LOG/'invocation.lock').open('a') as fd:
        fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        with engine.Pool(2) as w,One() as g,patch.object(ur.OpenerDirector,'open',note):
            s=selection();g.plan(s);g.phase='repeat'
            p='M153';a='rep_on4'
            try:
                engine.one(engine.QS[p],a,g,w,s['allocation'][p])
            except (ledger.BudgetStop,ValueError) as exc:
                append(LOG/'stops.jsonl',dict(utc=utctime(),failure=type(exc).__name__,problem='isolated seat rejected',stack=[['single_missing.py',0,'run']]))
                signal('isolated attempt stopped',type(exc).__name__,events)
                return
            require(g.tried and not g.permits and g.local()[0]==22215,'not exactly one')
            z=g.match('single.receipt')
            require(z['ok'] and z['n']==22215,'single failed')
            signal('single outstanding receipt arrived',z['n'])
if __name__=='__main__':run()
