"""Build a macOS Seatbelt command. Only the host launches this command."""
from common import PY,ROOT,json,Path

def isolate(w,cmd):
    w=Path(w).resolve()
    if w==ROOT or any(w==p or p in w.parents or w in p.parents
                     for p in (ROOT/'hidden',Path.home()/'.codex',Path.home()/'.ssh')):
        raise ValueError('unsafe workspace')
    scratch=w/'.scratch'
    scratch.mkdir(exist_ok=True)
    if scratch.is_symlink():raise ValueError('unsafe scratch')
    quote=lambda p:json.dumps(str(p),ensure_ascii=False)
    profile=f"""(version 1)
(deny default)
(allow process*)
(allow sysctl-read)
(allow mach-lookup)
(allow file-read*)
(allow file-write* (subpath {quote(w)}) (literal "/dev/null"))
(deny file-read* file-write* (subpath {quote(ROOT/'hidden')}) (subpath {quote(Path.home()/'.codex')}) (subpath {quote(Path.home()/'.ssh')}))
(deny file-read* (subpath {quote(ROOT/'run')}))
(deny file-read-data (require-all (subpath {quote(ROOT/'ladder_work')}) (require-not (subpath {quote(w)}))))
(deny network*)
"""
    return ['/usr/bin/sandbox-exec','-p',profile,*cmd]

def host_check():
    import subprocess, tempfile
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        w=Path(tmp)
        (w/'ok.txt').write_text('ok')
        probe="""from pathlib import Path
import socket,sys
assert Path('ok.txt').read_text()=='ok'
Path('.scratch/probe').write_text('ok')
Path('probe').write_text('ok')
for directory in sys.argv[1:]:
    try:list(Path(directory).iterdir())
    except PermissionError:continue
    raise SystemExit('unexpected directory access')
try:socket.socket().bind(('127.0.0.1',0))
except PermissionError:pass
else:raise SystemExit('unexpected network access')
print('Seatbelt OK')
"""
        cmd=isolate(w,[str(PY),'-B','-c',probe,str(ROOT/'hidden'),str(Path.home()/'.codex')])
        subprocess.run(cmd,cwd=w,check=True,timeout=10,
                       env=dict(PATH='/usr/bin:/bin',HOME=str(w),TMPDIR=str(w/'.scratch')))
        from common import pytest
        (w/'test_smoke.py').write_text("def test_read(): assert open('ok.txt').read() == 'ok'\n")
        result=pytest(w,['test_smoke.py'],secure=True)
        if result['rc'] or result.get('nodes')!={'test_smoke.py::test_read':'passed'}:
            raise RuntimeError(result)
        print('pytest OK')

if __name__=='__main__':
    import sys
    if sys.argv[1:]==['--host-check']:host_check()
