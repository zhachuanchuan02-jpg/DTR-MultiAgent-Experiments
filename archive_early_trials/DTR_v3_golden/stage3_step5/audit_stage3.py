#!/usr/bin/env python3
"""Always offline. Synthetic acceptance is not a research certificate."""
import os,sys
sys.dont_write_bytecode=True
from pathlib import Path
here=Path(__file__).resolve().parent
os.chdir(here)
sys.path.insert(0,str(here))
from run_stage3 import bootstrap
def main():
    import argparse
    parser=argparse.ArgumentParser(description='Stage 3 independent offline audit',allow_abbrev=False)
    parser.add_argument('--verify-offline',action='store_true',help='verify offline release only, without a live run')
    args=parser.parse_args()
    import freeze
    qs=freeze.verify()
    if args.verify_offline:
        print('OFFLINE_ACCEPTED | archived synthetic tests | release verified | no real trial certificate')
        return
    if not (here/'live/INFERENCE_COMPLETE.json').is_file():
        parser.exit(2,'No completed live evidence. No STAGE3_ACCEPTANCE granted.\n')
    from review import audit
    result=audit(here/'live',qs)
    print(result['status'],'eligible',result['eligible'],'/',result['scope'])
if __name__=='__main__':
    bootstrap(False)
    main()
