"""Whitelisted provider adapters. No import time network or credential access."""
from common import *
import urllib.request as ur,urllib.error,ssl,threading
from protocol import count
HOST='https://co.air-outer.com'
URL=HOST+'/desk/v2/open/cost'
CHAT=HOST+'/v1/chat/completions'
K=('input_tokens','cache_read_tokens','output_tokens','reasoning_tokens','total_tokens')
COUNTS=(*K,'success_calls','failed_calls','total_calls')
RETRY=(429,500,502,503,504,529)
TRANSIENT_DISCONNECTS=frozenset(('RemoteDisconnected','IncompleteRead','ConnectionResetError','TimeoutError','URLError'))
FAILURE_KEYS={'valid','http','failure','request_sha','utc_start','utc_end','latency_s','local_input','local_output'}
def clean_rejection(rec):
    return rec.get('valid') is False and 'usage' not in rec and set(rec)<=FAILURE_KEYS and rec.get('local_output',0)==0
def transient(rec):
    return (type(rec.get('http')) is int and rec['http']==0 and clean_rejection(rec)
            and type(rec.get('failure')) is str and rec.get('failure') in TRANSIENT_DISCONNECTS)
def rejected(rec):
    return (type(rec.get('http')) is int and rec['http'] in RETRY and
            clean_rejection(rec))
def recovery_gate(root):
    from design import PINS
    stop=root/'DISPATCH_STOPPED'
    require(not stop.is_symlink() and stop.is_file() and read(stop).get('reason')=='unknown delivery','not a disconnect stop')
    require(fhash(V3/'main_step5/DISPATCH_STOPPED')==PINS['main_step5/DISPATCH_STOPPED'],'main stop drift')
    require(not os.path.lexists(ROOT/'DISPATCH_STOPPED') and
            not any(os.path.lexists(p/k) for p in (ROOT,root) for k in ('INFERENCE_COMPLETE.json','STAGE3_ACCEPTANCE.json','STAGE3_ACCEPTANCE','RECONCILIATION_BLOCKED')),'closed or protected')
    return fhash(stop)
def tokens(u):
    cache=[u[k]for k in ('cached_tokens','prompt_cache_hit_tokens','cache_read_input_tokens') if k in u]
    if 'prompt_cache_miss_tokens' in u:cache.append(u['prompt_tokens']-u['prompt_cache_miss_tokens'])
    require(cache and len(set(cache))==1 and 'reasoning_tokens' in u,'incomplete usage split')
    hit=cache[0]
    vec=(u['prompt_tokens']-hit,hit,u['completion_tokens'],u.get('reasoning_tokens',0),u['total_tokens'])
    require(all(type(n)==int and n>=0 for n in vec) and sum(vec[:3])==vec[-1] and vec[3]<=vec[2]<=4096,'bad usage')
    require(u.get('prompt_cache_miss_tokens',vec[0])==vec[0],'cache mismatch')
    return vec
def token_fields(u):
    a={}
    for name in ('cached_tokens','reasoning_tokens'):
        values=[v[name]for v in (u,u.get('prompt_tokens_details') or {},u.get('completion_tokens_details') or {}) if name in v]
        if values:
            require(all(type(c)==int for c in values) and len(set(values))==1,'counter disagreement')
            a[name]=values[0]
    for name in ['prompt_tokens','completion_tokens','total_tokens','prompt_cache_hit_tokens','prompt_cache_miss_tokens','reasoning_tokens','cache_read_input_tokens']:
        if type(u.get(name))==int:a[name]=u[name]
    for kind in ('prompt_tokens_details','completion_tokens_details'):
        for k in ('reasoning_tokens','cached_tokens','text_tokens'):
            v=(u.get(kind) or {}).get(k)
            if type(v)==int:a[k if k!='text_tokens' else kind+'_'+k]=v
    for k in ('cost','total_cost','amount'):
        if type(u.get(k)) in (float,int):a[k]=u[k]
    a['cached_tokens']=tokens(a)[1]
    return a
def _load_at_runtime():
    key=os.getenv('STEP_THESIS_API_KEY','').strip()
    require(os.getenv('STEP_THESIS_BASE_URL','').strip().rstrip('/') in ('',HOST+'/v1'),'host mismatch')
    if not key:
        for ln in (Path.home()/'.zshrc').read_text().splitlines():
            m=re.fullmatch(r"""\s*(?:export\s+)?STEP_THESIS_API_KEY\s*=\s*(['"]?)([^'"\s#$]+)\1\s*(?:#.*)?""",ln)
            if m:key=m[2];break
    require(key and not any(c.isspace() for c in key),'no configured access')
    return key
class FixedURL(ur.HTTPRedirectHandler):
    def redirect_request(self,*a,**kw):return None
def normalize(a,b,req,start,dt):
    return dict(b,utc_start=start,utc_end=utctime(),latency_s=round(dt,6),request_sha=sha(req),
        local_input=sum(count(x['content']) for x in req['messages']),local_output=count(b.get('content','')))
class Live:
    live=True
    delay=0.85
    def __init__(self,root,*,meter_only=False):
        self.root=root; self.stop=threading.Event(); self.meter_only=meter_only
        self.guard()
    def guard(self):
        import sys
        require(self.root==ROOT/'live' and '--live' in sys.argv and Path(sys.argv[0]).resolve()==ROOT/'run_stage3.py','no live authorization')
        if self.meter_only:
            require(not self.stop.is_set() and {'--resume','--reconcile-unknown'}.issubset(sys.argv[1:]),'meter only')
            recovery_gate(self.root)
            return
        require(not self.stop.is_set() and not any(os.path.lexists(p/k) for p in (ROOT,self.root) for k in ('DISPATCH_STOPPED','INFERENCE_COMPLETE.json','STAGE3_ACCEPTANCE.json','STAGE3_ACCEPTANCE','RECONCILIATION_BLOCKED')),'closed')
    def fetch(self,req=None):
        require(not self.meter_only or req is None,'meter only')
        self.guard()
        k=_load_at_runtime()
        body=None if req is None else canonical(req).encode()
        require(not body or k.encode() not in body,'unsafe request')
        headers={'Authorization':'Bearer '+k,'Accept':'application/json','User-Agent':'DTR-Stage3/1.0'}
        if body:headers['Content-Type']='application/json'
        obj=ur.Request(URL if body is None else CHAT,data=body,headers=headers)
        self.guard()
        with ur.build_opener(ur.ProxyHandler({}),FixedURL).open(obj,timeout=40 if body is None else 300) as f:
            txt=f.read().decode('utf-8')
        require(k not in txt,'unsafe response')
        return json.loads(txt,parse_float=D)
    def meter(self):
        for pause in (0,3,10,30):
            if pause:time.sleep(pause)
            try:
                u=self.fetch()['data']['usage_summary']
                require(u['cost_currency']=='CNY','currency')
                return dict(utc=utctime(),used=str(D(u['used'])),summary_total=str(D(u['total'])),currency='CNY',**{k:u[k] for k in COUNTS})
            except Exception as ex:
                if getattr(ex,'code',None)==403:self.stop.set();raise RuntimeError('HTTP 403') from None
        raise RuntimeError('meter unavailable')
    def send(self,req,slot,offset):
        require(not self.meter_only,'meter only')
        begin=utctime();t=time.monotonic()
        try:
            if self.stop.wait(offset):raise RuntimeError('closed')
            begin=utctime();t=time.monotonic()
            obj=self.fetch(req)
            require(obj['model']=='step-5','unexpected model')
            c=obj['choices'][0];out=c['message'].get('content') or '';end=c.get('finish_reason') or ''
            require(isinstance(out,str) and re.fullmatch(r'[\w.-]{0,45}',end),'reply shape')
            rec=dict(valid=True,http=200,content=out,model='step-5',finish=end,usage=token_fields(obj['usage']))
        except Exception as ex:
            status=getattr(ex,'code',0)
            if type(status)==int and 400<=status<500 and status not in RETRY:self.stop.set()
            rec=dict(valid=False,http=status if type(status)==int else 0,failure=type(ex).__name__)
        return normalize(None,rec,req,begin,time.monotonic()-t)
