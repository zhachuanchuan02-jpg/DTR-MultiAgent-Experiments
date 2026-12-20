"""Independent stratified checks on the received barriers only, separate from any full-run signoff."""
from common import *
import negative
BASE=ROOT/'checkpoint_22214'
V=BASE/'audit'
def completed_events():
    n=0
    for p,a in all_experiments():
        for r in ([1,2] if a=='prefix' else [3,4,5]):
            f=folder(p,a)/(str(r)+'.json')
            if not f.exists():continue
            e=read(f)
            require(e['sha']==sha(e['body']) and len(e['body']['events'])==4,'incomplete cohort')
            for event in e['body']['events']:
                yield (p,a,r,event['seat']),event
                n+=1
    require(n==22208,'not this checkpoint')
def interim_block(p,a):
    f=DATA/'blocks'/p/(a+'.json')
    if f.exists():return read(f)
    seen=[read(u)['body']['events'] for u in sorted(folder(p,a).glob('*.json'))]
    return dict(events=[e for batch in seen for e in batch])
def run():
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'wrong scope')
    negative.AUDIT=V
    negative.events_by_index=completed_events
    negative.block=interim_block
    negative.run()
    v=read(V/'negative.json')
    signal('interim only',v['sampled'],v['unexpected_success'])
if __name__=='__main__':run()
