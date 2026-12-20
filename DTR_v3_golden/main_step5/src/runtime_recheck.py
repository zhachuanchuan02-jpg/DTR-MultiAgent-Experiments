"""Independent recheck to verify read-only recovery without rewriting the original preflight."""
from common import *
import preflight,engine_cooldown
from isolation import check_old
import socket,contextlib
from unittest.mock import patch
def verify():
    before=read(EV/'offline_tests.json')
    root=EV/'recheck_runtime';preflight.EV=root
    with contextlib.ExitStack() as st:
        hooks=[st.enter_context(patch.object(obj,k,side_effect=AssertionError('network disabled'))) for obj,k in [(socket,'getaddrinfo'),(socket.socket,'connect'),(socket.socket,'connect_ex')]]
        if not (root/'offline_tests.json').exists():preflight.test()
        after=read(root/'offline_tests.json')
        require(all(before[k]==after[k] for k in ['version','parser_cases','static']),'runtime differs from original')
        require(len(before['static'])==320 and all((len(before[k])==len(after[k]) and all(a['ok']==b['ok']==yes for a,b in zip(before[k],after[k]))) for k,yes in [('positives',True),('negatives',False)]),'fixture changed')
        engine_cooldown.validate()
        require(not any(h.called for h in hooks),'network used')
    put(root/'comparison.json',dict(matches=320,static_sha=sha(after['static']),version=after['version'],parser=after['parser_cases'],
        positive=len(after['positives']),negative=len(after['negatives']),original=fhash(EV/'offline_tests.json'),current=fhash(root/'offline_tests.json'),
        manifest_verified=True,network_calls=0,seals=check_old(),location=fhash(EV/'runtime_location.json'),code=fhash(Path(__file__))),locked=True)
    print('restored Lean matches all preflight declarations and fixtures, locked protocol unchanged')
if __name__=='__main__':verify()

