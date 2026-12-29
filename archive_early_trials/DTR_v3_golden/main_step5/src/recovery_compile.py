"""Recompile surviving positive declarations in a new audit directory, entirely offline.
It cannot label an experiment complete. No archived kernel outputs are used.
"""
from recovery_barriers import *
import certificates,shutil,concurrent.futures
from unittest.mock import patch
def run():
    require(read(DR/'replay.json')['status']=='PARTIAL_NO_ORIGINAL_LEDGER','wrong scope')
    require((ROOT/'DISPATCH_STOPPED').is_file() and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'not stopped')
    shutil.copyfile(AUDIT/'primary_scope.json',DR/'primary_scope.json')
    certificates.AUDIT=DR
    # Reserve capacity for the original, already running, long verification.
    ex=concurrent.futures.ThreadPoolExecutor
    with patch.object(concurrent.futures,'ThreadPoolExecutor',side_effect=lambda n:ex(max_workers=1)):
        certificates.run()
    z=read(DR/'kernel.json')
    require(z['accepted']==z['claims']==read(DR/'replay.json')['positive_candidates'],'surviving positive checks')
    put(OUT/'PositiveAuditPartial.json',dict(status='PARTIAL',scope='committed rounds only',gate=False,full_ledger=False,**z))
if __name__=='__main__':run()
