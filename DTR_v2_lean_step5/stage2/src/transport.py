from common import *
import time,desk,urllib.error
def token_fields(usage):
    safe={}
    for name in ['prompt_tokens','completion_tokens','total_tokens','prompt_cache_hit_tokens','prompt_cache_miss_tokens','reasoning_tokens','cache_read_input_tokens']:
        if type(usage.get(name))==int:safe[name]=usage[name]
    for kind in ('prompt_tokens_details','completion_tokens_details'):
        for k in ('reasoning_tokens','cached_tokens','text_tokens'):
            v=(usage.get(kind) or {}).get(k)
            if type(v)==int:safe[k if k!='text_tokens' else kind+'_'+k]=v
    for k in ('cost','total_cost','amount'):
        if isinstance(usage.get(k),(float,int)):safe[k]=usage[k]
    return safe
def sanitized(s):
    if not isinstance(s,str): return ''
    if desk.config() in s or re.search(r'(?i)(?:sk-[a-zA-Z\d_-]{12,}|Bearer\s+\S{10,}|STEP_THESIS_API_KEY\s*=)',s):
        raise ValueError('sensitive content excluded')
    return s
def send(payload,permit):
    desk.boundary()
    t=time.monotonic()
    try:
        d=desk.request(payload,timeout=260,permit=permit)
        ch=d['choices'][0]; msg=ch['message']
        model=d.get('model','')
        require(bool(re.fullmatch(r'[a-zA-Z0-9./_-]{1,75}',model)),'unknown model identity')
        us=token_fields(d['usage'])
        require('prompt_tokens' in us and 'completion_tokens' in us,'missing usage')
        result=dict(valid=True,model=sanitized(model),usage=us,content=sanitized(msg.get('content') or ''),
                    finish=sanitized(ch.get('finish_reason') or '')[:45])
    except Exception as e:
        code=getattr(e,'code',0)
        result=dict(valid=False,failure=type(e).__name__,http=int(code) if isinstance(code,int) else 0)
        if isinstance(e,urllib.error.HTTPError) and code in (400,422):
            try:
                b=e.read(2048).decode().lower()
                result['parameters']=[s for s in ('seed','temperature','reasoning_effort','max_tokens','max_completion_tokens','response_format') if s in b]
            except Exception:pass
    return dict(**result,utc_end=utctime(),latency_s=round(time.monotonic()-t,3))
