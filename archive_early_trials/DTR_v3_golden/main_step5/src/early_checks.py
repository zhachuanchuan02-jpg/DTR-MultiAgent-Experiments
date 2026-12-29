"""Partial integrity check of the first few settled prefix blocks. No inferencing."""
from common import *
import replay,stats_b
def run(limit=56):
    cc=replay.Replay(True)
    for i in range(limit):
        p=f'M{i+1:03}';cc.play(p,'prefix')
        for e in block(p,'prefix')['events']:
            x=cc.seats[p,'prefix',e['round'],e['seat']][-1]
            code=replay.parse(json.loads(x['answer'])['content'])['proof']
            require(stats_b.tactics(code)==e['tactics'] and stats_b.errhash(e['full'].get('error'),code)==e['error'],'route')
    signal('preliminary prefix reconstruction',len(cc.rec),len(cc.seen),'positive candidates',len(cc.jobs))
    if '--certs' in sys.argv:
        import certificates
        jobs=[v for v in cc.jobs if v['case']['tag'].endswith('.full')][:15]+[v for v in cc.jobs if v['case']['tag'].endswith('.lemma')][:15]
        certified=certificates.process(0,jobs,cc.qs,ROOT/'work'/'sample_kernel')
        require(len(jobs)==len(certified),'sample failed');signal('clean verifier sanity check',len(certified))
if __name__=='__main__':run()
