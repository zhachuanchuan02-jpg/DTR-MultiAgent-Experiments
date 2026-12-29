"""Run the router's JSON entry point locally with only Codex enabled."""
from core import *
import importlib.util,contextlib,io
def refresh():
    os.environ['QUOTA_SYNC_URL']=''
    path=Path.home()/'.gemini/config/skills/multi-model-router/scripts/check_quota.py'
    spec=importlib.util.spec_from_file_location('quota_reader',path)
    reader=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    reader.collect_step_quota=reader.collect_qoder_quota=lambda:None
    sys.argv=[str(path),'--json']
    with contextlib.redirect_stdout(io.StringIO()) as buf:reader.main()
    data=json.loads(buf.getvalue())['codex']
    q=data['seven_day']
    used=float(q['used_percent'])
    require(int(q['window_minutes'])==10080 and 0<=used<=100,'invalid quota')
    put(ROOT/'quota7d.json',dict(window_minutes=10080,used_percent=used,timestamp=time.time(),
        sampled_at=data.get('sampled_at'),resets_at=q.get('resets_at')))
    print(now(),'7d used',used,flush=True)
if __name__=='__main__':refresh()
