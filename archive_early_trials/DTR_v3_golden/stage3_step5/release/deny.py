"""Test the frozen CLI and constructors with sockets, writes, credentials, SQLite and process launches denied."""
import os, sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
cli=root/'run_stage3.py'
assert Path.cwd()==root and sys.flags.isolated and sys.dont_write_bytecode
assert os.environ.get('HOME')==str(root/'release/no-home')
denied=[]
events=[]
def forbid(event):
    denied.append(event)
    raise PermissionError('offline guard')
def guard(ev,args):
    if ev.startswith(('socket.','sqlite3.connect','subprocess.','urllib.','http.client.')) or ev in {
       'os.exec','os.system','os.posix_spawn','os.fork','os.remove','os.mkdir','os.rename','os.link',
       'os.rmdir','os.symlink','os.chmod','os.truncate'}:
        forbid(ev)
    if ev=='open' and not isinstance(args[0],int):
        p=Path(os.fsdecode(args[0]))
        if p.name in {'.zshrc','.env','auth.json'}:forbid('credential file')
        if args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC):forbid('write')
sys.addaudithook(guard)
import runpy, json, hashlib
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(root/'SHA256SUMS')=='49fcc7f0602eb0688c0719588be56e15248be2f4693e60d5b8bba7253e26930f'
for line in (root/'SHA256SUMS').read_text().splitlines():
    h,n=line.split('  ',1)
    assert digest(root/n)==h
assert (root/'DISPATCH_STOPPED').is_file() and (root/'live/DISPATCH_STOPPED').is_file()
def trace(f,e,arg):
    if e=='call':
        name=f.f_code.co_name
        if f.f_globals.get('__name__')=='transport' and name=='_load_at_runtime':forbid('credential loader')
        if name in ('check_live','guard','recovery_gate') and f.f_globals.get('__name__') in ('ledger','transport'):
            return trace
    if e=='exception' and arg[0] is ValueError:
        events.append((f.f_code.co_name,str(arg[1])))
    return None
sys.settrace(trace)
def report(kind):
    assert not denied
    print(json.dumps(dict(entry=kind,rejections=events,prohibited_attempts=denied),sort_keys=True))
if sys.argv[1:] == ['--constructors']:
    sys.path.insert(0,str(root/'src'))
    sys.argv=[str(cli),'--live','--resume']
    import ledger,transport
    def refuses(fn,msg):
        try:fn()
        except ValueError as e:
            assert str(e)==msg
        else:raise AssertionError('entry open')
    base=root/'live'
    refuses(lambda:transport.Live(base),'closed')
    refuses(lambda:ledger.Writer(base,None,{}),'dispatch blocked')
    sys.argv.append('--reconcile-unknown')
    refuses(lambda:transport.Live(base,meter_only=True),'not a disconnect stop')
    assert events==[('guard','closed'),('check_live','dispatch blocked'),('recovery_gate','not a disconnect stop'),('guard','not a disconnect stop')],events
    report('Live, Writer, meter-only')
else:
    sys.argv=sys.argv[1:]
    assert Path(sys.argv[0]).resolve()==cli and sys.argv[1:]==['--live','--resume']
    try:runpy.run_path(str(cli),run_name='__main__')
    except SystemExit as e:
        assert e.code==2 and events==[('check_live','dispatch blocked')]
        report('run_stage3.py --live --resume')
        raise
    raise AssertionError('CLI did not fail closed')
