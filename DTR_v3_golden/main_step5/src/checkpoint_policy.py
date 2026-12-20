"""Model and control audit on the completed set of 150 only. No API, no final approval."""
from checkpoint_audit import *
from shutil import copyfile
def run():
    check()
    import check_cv,prior,control
    require(read(OUT/'DualStatistics.json')['differences']==0 and read(OUT/'MainStep5Audit.json')['status']=='INTERIM','kernel review still pending')
    ctl=BASE/'control';ctl.mkdir(exist_ok=True)
    for fp in ['DECISIONS.md','DECISIONS.sha256']:
        if not (ctl/fp).exists():copyfile(ROOT/'control'/fp,ctl/fp)
        require(fhash(ctl/fp)==fhash(ROOT/'control'/fp),'proposal drift')
    for component in (check_cv,prior,control):component.CTL=ctl;component.ANA=OUT;component.AUDIT=V
    control.fit(interim=True)
    prior.propose(interim=True)
    require(not read(ctl/'policy.json')['authorization'] and read(ctl/'prior.json')['authorization']=='PENDING','policy close')
    print('offline candidate only, zero held-out cases',read(ctl/'checked.json')['independent'])
if __name__=='__main__':run()
