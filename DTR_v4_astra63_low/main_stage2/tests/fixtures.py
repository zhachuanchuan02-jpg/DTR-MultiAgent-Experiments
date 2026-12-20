from common import *
from plan import *
from engine import Engine
from synthetic import *
def make():
    qs=pool_rows()
    inputs=prepare_inputs()
    p=dict(index=schedule(qs,inputs['sources']),slots=allocation(),statistics=stats_plan(),model=MODEL,arms=list(ARMS),effort='low',version=VERSION)
    qs=synthetic_inputs(p)
    inputs=dict(sources=inputs['sources'],shield=dict(names={},fragments=[],whole_proof_sha=[],coverage='synthetic'))
    return p,inputs,qs
