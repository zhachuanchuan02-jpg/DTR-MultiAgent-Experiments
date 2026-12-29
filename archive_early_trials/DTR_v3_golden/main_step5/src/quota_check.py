"""Read only the official cost endpoint. Project budget and optional validity fields only."""
from common import *
import bill, urllib.request as ur
def run():
    from ledger_receipts import boundary
    boundary();secret=bill.credential()
    req=ur.Request(bill.URL,headers={'Authorization':'Bearer '+secret,'Accept':'application/json','User-Agent':'DTR-v3-probe/1.0'})
    with ur.build_opener(bill.FixedURL).open(req,timeout=35) as r:s=r.read().decode()
    require(secret not in s,'sensitive');data=json.loads(s,parse_float=D)['data']
    ans={}
    names=['expired','expireTime','expiresAt','expire_at','expires_at','expire_time','valid_to','valid_until','start_time','end_time','start_at','end_at','deadline','deadline_at','enable','enabled','is_enabled','available','status','state','balance','total','used','total_calls','daily_limit','daily_quota','week_limit','daily_used','rpm','tpm','disabled','is_active','is_expired','created_at','updated_at','last_updated_at']
    def fields(d,tag):
        for name in names:
            v=d.get(name)
            if (type(v) in (int,bool,D) and len(str(v))<21 or type(v)==str and re.fullmatch(r'[0-9.+:T Z-]{1,32}|active|pending|granted|expired|enabled|unavailable|blocked|suspended|disabled|revoked|frozen|available',v,re.I)):
                ans[tag+'.'+name]=str(v)
    fields(data,'data');fields(data.get('usage_summary',{}),'summary')
    for name,d in data.items():
        if name in ('grant','budget','quota','project','validity','account','user_quota','budget_info','usage_limit') and type(d)==dict:fields(d,name)
    return ans
if __name__=='__main__':
    try:
        a=run();append(EV/'validity.jsonl',dict(utc=utctime(),fields=a));print(a)
    except Exception as ex:print(type(ex).__name__,getattr(ex,'code',None))
