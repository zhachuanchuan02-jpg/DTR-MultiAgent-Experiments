"""Read-only rerun of every bounded submission with exact dependency detection.
No regenerated board is allowed to replace a recorded board.
"""
from boundary_audit import *
from verifier import Worker
from metrics import getruns
import argparse
def rejudge(prefix=True):
    tag='prefix' if prefix else 'suffix'
    instances=[];labels=[];semantic_edges=[];general=[];mismatch=[]
    start=utctime()
    prior=Recorded.verify
    def checking(self,q,body,visible=None,side=None):
        known=prior(self,q,body,visible,side)
        actual=w.verify(q,body,visible,side)
        e=self.events[self.s]
        meta=dict(id=q['id'],arm=self.run['arm'],r=e['round'],seat=e['seat'],kind='lemma' if side else 'full')
        instances.append(dict(**meta,online=known['ok'],second=actual['ok']))
        if known['ok']!=actual['ok']:
            mismatch.append(dict(**meta,online=known['ok'],second=actual['ok'],error=actual.get('error','')[:400]))
        if actual['ok']:
            require(actual['source_sha']==known['source_sha'],'accepted artifact changed')
            earlier={v for v in known['semantic'] if re.fullmatch('L[1-6][1-4]',v)}
            if earlier!=set(actual['semantic']):
                semantic_edges.append(dict(**meta,original=sorted(earlier),corrected=actual['semantic']))
            if side and e['round'] in (2,4,5):
                shared=set(actual['direct'])<=set(e['public_in'])
                if e['shared']!=shared:
                    labels.append(dict(**meta,online=e['shared'],recomputed=shared,raw=known['direct'],exact=actual['semantic'],release=actual['direct']))
            general.append(dict(**meta,source=actual['source_sha'],semantic=actual['semantic'],release=actual['direct']))
        return known
    qs,runs=getruns()
    with Worker(exact=True) as w,patch.object(Recorded,'verify',checking):
        # boundary_audit replays actual recorded outcomes, not new predictions.
        for q in qs:
            for arm,d in runs.get(q['id'],{}).items():
                if prefix!=(arm=='prefix'):continue
                guard=Recorded(d); origsolve=team.solve
                def solve(mock,q,r,i,*args):
                    mock.s=i-1
                    return origsolve(mock,q,r,i,*args)
                def compare_file(path,obj,**kw):require(read(path)==obj,'changed record')
                with patch.object(team,'solve',solve),patch.object(team,'put',compare_file):
                    team.run(q,arm,guard,guard,d['config'])
    summary=dict(start=start,end=utctime(),scope=tag,n=len(instances),accepted=len(general),different_verdicts=len(mismatch),
                 altered_publicity=len(labels),different_semantic_edges=len(semantic_edges),engine_sha=fhash(ROOT/'lean_env/WorkerExact.lean'))
    put(ROOT/'analysis'/('rejudge_'+tag+'.json'),dict(**summary,diffs=mismatch,visibility=labels,changed_edges=semantic_edges,checked=general,instances=instances))
    print(summary,flush=True)
    require(not mismatch,'unexpected differences')
    require(not any(v['online'] and not v['recomputed'] for v in labels),'potential nonpublic references')
if __name__=='__main__':rejudge(sys.argv[1]=='prefix')
