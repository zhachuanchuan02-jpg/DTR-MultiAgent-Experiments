"""Narrow StepThesis client. Only whitelisted numerics go into a cost record."""
import os,json,time,urllib.request,urllib.error,re,sys,datetime as dt
from decimal import Decimal
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
BASE="https://co.air-outer.com/v1"
def stamp():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="milliseconds")
def config():
    cfg={s:os.environ.get("STEP_THESIS_"+s,"").strip() for s in ("API_KEY","BASE_URL")}
    if not all(cfg.values()):
        try:
            for line in (Path.home()/".zshrc").read_text().splitlines():
                m=re.fullmatch(r"""\s*(?:export\s+)?STEP_THESIS_(API_KEY|BASE_URL)\s*=\s*(['"]?)([^'"\s#$]+)\2\s*(?:#.*)?""",line)
                if m and not cfg[m[1]]: cfg[m[1]]=m[3]
        except OSError: pass
    if (cfg["BASE_URL"] or BASE).rstrip("/")!=BASE or not cfg["API_KEY"]: raise RuntimeError("endpoint or credential unavailable")
    return cfg["API_KEY"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*a,**kw): return None
def locked():
    return any(p.exists() for p in (ROOT/'STAGE2_CLOSED',ROOT.parent/'STAGE2_CLOSED',ROOT/'DISPATCH_STOPPED'))
def boundary():
    if locked():raise RuntimeError('Stage 2 closed')
    if not all((ROOT.parent/x).is_file() for x in ('GATE1_CLOSED','GATE1_5_CLOSED')):raise RuntimeError('prior closure absent')
    if not (ROOT/'data/authorization.json').is_file():raise RuntimeError('Stage 2 not authorized')
def request(payload=None,timeout=40,permit=None):
    if payload is not None:
        boundary()
        from spending import take
        take(permit,payload)
    elif not (ROOT/'data/preflight.json').is_file():raise RuntimeError('preflight required')
    key=config()
    url=BASE+"/chat/completions" if payload is not None else BASE[:-3]+"/desk/v2/open/cost"
    headers={"Authorization":"Bearer "+key,"Accept":"application/json","User-Agent":"ask-step-cli/1.0"}
    if payload is not None: headers["Content-Type"]="application/json"
    req=urllib.request.Request(url, data=None if payload is None else json.dumps(payload,ensure_ascii=False).encode(),headers=headers)
    with urllib.request.build_opener(NoRedirect).open(req,timeout=timeout) as res:
        raw=res.read().decode()
        if key in raw: raise ValueError("redacted")
        return json.loads(raw)
def cost(label):
    path=ROOT/'logs/billing.jsonl'
    for i in range(4):
        try:
            summary=request()["data"]["usage_summary"]
            if summary["cost_currency"]!="CNY": raise ValueError("unexpected currency")
            value=Decimal(str(summary["used"]))
            if not (value.is_finite() and value>=0): raise ValueError("invalid cost")
            base=Decimal(json.loads(path.open().readline())["used"]) if path.exists() else value
            rec=dict(utc=stamp(),label=label,used=str(value),delta=str(value-base),currency="CNY")
            for k in ("total_calls","success_calls","failed_calls","input_tokens","output_tokens","total_tokens","reasoning_tokens","cache_read_tokens","cache_creation_tokens","last_updated_at"):
                if isinstance(summary.get(k),int):rec[k]=summary[k]
            with path.open('a') as f:
                f.write(json.dumps(rec)+'\n'); f.flush(); os.fsync(f.fileno())
            return rec
        except Exception as e:
            reason=type(e).__name__+str(getattr(e,'code',''))+type(getattr(e,'reason',None)).__name__
            if i<3: time.sleep(2**i)
    raise RuntimeError("cost unavailable/billing paused "+reason)
if __name__=='__main__': raise SystemExit('Use the audited meter entrypoint only.')
