"""Optional non-generation model-list and accounting check. No IDs except step-5 stored."""
from common import *
import desk, urllib.request
def check():
    b=desk.cost('model_status.before')
    rec=dict(utc=utctime())
    try:
        req=urllib.request.Request(desk.BASE+'/models',headers={'Authorization':'Bearer '+desk.config(),'Accept':'application/json','User-Agent':'ask-step-cli/1.0'})
        with urllib.request.build_opener(desk.NoRedirect).open(req,timeout=10) as res:
            d=json.loads(res.read())
        rec['listed']=any(r.get('id')=='step-5' for r in d['data'])
    except Exception as ex:rec['status']=getattr(ex,'code',type(ex).__name__)
    e=desk.cost('model_status.after')
    rec.update(call_delta=e['total_calls']-b['total_calls'],usage_delta=e['total_tokens']-b['total_tokens'],money_before=b['delta'],money_after=e['delta'])
    append(ROOT/'logs/metadata_checks.jsonl',rec)
    print(rec)
if __name__=='__main__':check()
