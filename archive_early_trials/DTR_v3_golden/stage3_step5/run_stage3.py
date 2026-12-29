#!/usr/bin/env python3
"""No network without the literal --live switch. No live flags on the audit entry."""
import os,sys
sys.dont_write_bytecode=True
from pathlib import Path
HERE=Path(__file__).resolve().parent
def bootstrap(online=False):
    os.umask(0o077)
    os.chdir(HERE)
    os.environ['TMPDIR']=str(HERE/'tmp')
    os.environ['PYTHONDONTWRITEBYTECODE']='1'
    for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[k]='1'
    exe=HERE.parent.parent/'DTR_v2_lean_step5/.venv/bin/python3'
    if not sys.flags.isolated or Path(sys.prefix)!=exe.parent.parent:
        os.execv(str(exe),[str(exe),'-B','-I',str(HERE/Path(sys.argv[0]).name),*sys.argv[1:]])
    sys.path.insert(0,str(HERE/'src'))
    def restrict(event,args):
        if not online and event.startswith('socket.'):raise PermissionError('offline')
        if event=='open' and isinstance(args[0],(str,bytes,os.PathLike)):
            p=Path(os.fsdecode(args[0]))
            if p.name in ('.env','auth.json') or (not online and p.name=='.zshrc'):raise PermissionError('protected')
            if args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC):
                if HERE not in p.resolve().parents:raise PermissionError('outside run directory')
        if event=='subprocess.Popen':
            if Path(args[0]).absolute()!=HERE/'lean_env/runlean':raise PermissionError('only pinned Lean launcher')
    sys.addaudithook(restrict)
def main():
    import argparse
    cli=argparse.ArgumentParser(description='Stage 3 offline verification by default. Only --live enables billing and model calls.',allow_abbrev=False)
    cli.add_argument('--live',action='store_true',help='launch the approved paid stage')
    cli.add_argument('--resume',action='store_true',help='use the existing success ledger, including first launch')
    cli.add_argument('--reconcile-unknown',action='store_true',help='meter-only check of a stopped final disconnect batch, then resume')
    args=cli.parse_args()
    if args.reconcile_unknown and not (args.live and args.resume):
        cli.error('--reconcile-unknown requires both --live and --resume')
    import freeze
    qs=freeze.verify()
    if not args.live:
        cli.print_help()
        print('OFFLINE_ACCEPTED | 80 declarations | pinned policy and order | no network')
        return
    from ledger import check_live
    from common import ROOT
    from transport import Live
    from engine import run
    base=ROOT/'live'
    if args.reconcile_unknown:
        from disconnect import recover
        ids=recover(base,Live(base,meter_only=True))
        print('Confirmed zero unassigned usage. Retryable seat IDs:',ids,flush=True)
    check_live(base)
    result=run(base,Live(base),qs,resume=args.resume)
    print('Dispatch closed. Responses:',result['valid'],'High-water CNY:',result['high'],'Run audit_stage3.py offline.')
if __name__=='__main__':
    bootstrap('--live' in sys.argv[1:])
    try:main()
    except Exception as error:
        # Do not print HTTP exception payloads, headers or a credential environment.
        print('STOPPED',type(error).__name__,'Inspect local status and check the ledger before resuming.',file=sys.stderr)
        sys.exit(2)
