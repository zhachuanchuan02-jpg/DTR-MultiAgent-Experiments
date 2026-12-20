"""StepThesis reads. Only whitelisted usage fields are persisted."""
from base import *
import urllib.request as ur, urllib.error, ssl
HOST='https://co.air-outer.com'
URL=HOST+'/desk/v2/open/cost'
def credential():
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
def fetch():
    k=credential()
    req=ur.Request(URL,headers={'Authorization':'Bearer '+k,'Accept':'application/json','User-Agent':'DTR-v3-probe/1.0'})
    with ur.build_opener(FixedURL).open(req,timeout=35) as r:
        s=r.read().decode()
    if k in s:raise ValueError('sensitive response')
    x=json.loads(s,parse_float=D)['data'];u=x['usage_summary']
    require(u['cost_currency']=='CNY','currency')
    out=dict(utc=utctime(),used=str(D(str(u['used']))),currency='CNY')
    require(D(out['used']).is_finite() and D(out['used'])>=0,'amount')
    for k in ('total_calls','success_calls','failed_calls','input_tokens','output_tokens','total_tokens','reasoning_tokens','cache_read_tokens','cache_creation_tokens','last_updated_at'):
        if type(u.get(k))==int:out[k]=u[k]
    for label,d in [('summary',u),('data',x)]:
        for name in ('limit','total','total_cost','balance','remaining','remaining_balance','available','amount','quota','used_amount','total_amount','max_cost','remaining_cost','available_amount','remain','total_budget','budget','remaining_quota','cost_limit'):
            v=d.get(name)
            if type(v) in (int,D) or isinstance(v,str) and re.fullmatch(r'[0-9]+(?:\.[0-9]+)?',v):out[label+'_'+name]=str(v)
    return out
if __name__=='__main__':
    try:
        o=fetch();append(LOG/'preflight.jsonl',o);print(o)
    except Exception as e:print('meter unavailable',type(e).__name__,getattr(e,'code',0),type(getattr(e,'reason',None)).__name__)
