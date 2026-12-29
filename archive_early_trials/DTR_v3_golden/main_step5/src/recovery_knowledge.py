"""Private-proof and direct-proof usage review on completed cohorts only, using clean processes."""
from recovery_statistics import *
import knowledge as ka,knowledge_b as kb
def adapt(scope,target,out):
    out.mkdir(exist_ok=True,parents=True)
    for mod in [ka,kb]:
        mod.AUDIT=target;mod.ANA=out;mod.selection=lambda:scope;mod.all_experiments=lambda:sequence(scope)
def run(command):
    require(read(ROOT/'DISPATCH_STOPPED')['temporary'] and not (ROOT/'MAIN_STEP5_CLOSED').exists(),'scope')
    sel,prior,current=cohorts()
    loc=OUT/'knowledge_review';adapt(subset(sel,current),DR,loc)
    if command=='evaluate':
        if not (DR/'knowledge'/'groups.json').exists():
            ka.semantic();ka.test_one_step()
        ka.path_a();return
    require(command=='compare','unexpected command')
    win=wins(True);kb.run()
    left=read(DR/'knowledgeA.json');right=read(DR/'knowledgeB.json')
    n=compare_exact(left,right)
    # Preserve the 13-repeat comparison with older evidence separately.
    anchor=read(ANA/'DualStatistics.json')['knowledge']
    legacy=OUT/'reproduced_22214';rc=legacy/'knowledge';rc.mkdir(exist_ok=True)
    for f in ('groups.json','lookup.json','inventory.json'):
        shutil.copyfile(DR/'knowledge'/f,rc/f)
    # Run only the older cohort against the identical proposition groups. No reassignment of a score.
    original=legacy/'bit_identical/audit/certified.jsonl'
    require(fhash(original)==index()['checkpoint_22214/audit/certified.jsonl'],'historical certificate binding')
    shutil.copyfile(original,legacy/'certified.jsonl')
    adapt(subset(sel,prior),legacy,legacy/'knowledge_tables')
    ka.path_a();kb.run()
    old=read(legacy/'knowledgeA.json');nn=compare_exact(old,read(legacy/'knowledgeB.json'))
    require(compare_exact(old,anchor)==nn and n==nn,'knowledge drift')
    micro=read(DR/'knowledge_micro.json')
    require(micro['differences']==0,'knowledge micro')
    put(OUT/'KnowledgePartial.json',dict(status='PARTIAL',primary=150,repeats=len(current),old_repeats=len(prior),
        comparisons=n,original_equalities=nn,disagreements=0,gate=False,micro=micro,private_checks=fhash(DR/'knowledge/groups.json'),
        scores=[fhash(DR/f'knowledge{i}.json') for i in 'AB']))
    print('Knowledge fields',n,'records',micro,'legacy comparison',nn)
if __name__=='__main__':run(sys.argv[1])
