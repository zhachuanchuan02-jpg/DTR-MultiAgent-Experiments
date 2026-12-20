from fixtures import *
def test():
    with Worker(exact=True) as w:
        initial=verify(w)
        require(all(x['actual']==x['expected'] for x in initial),'regression')
        r=read(ROOT.parent/'logs/runs/M064/prefix.json')
        side=r['events'][5]['lemma']
        require(side['ok'] and any('._proof_' in f for f in side['direct']),'no auxiliary fixture')
        a=w.raw(dict(mode='verify',items=side['items']))
        require(a['ok'] and a['proofs'][-1]['deps']==[],'synthetic subproof counted as a board fact')
        q=question('(x : ℝ) (hx : x = 2)','x*x + 1 = 5',['x','hx'])
        v=w.verify(q,'rw [hx]; norm_num',side=('L11','x*x = 4'))
        require(v['ok'] and v['direct']==[],'incorrect local dependency')
        cards={'L11':dict(**v,id='L11')}
        b=w.verify(q,'linarith [L11]',cards,side=('L23','x*x+3 = 7'))
        require(b['ok'] and b['semantic']==['L11'] and b['direct']==['L11'],'missing dependency')
        c=w.verify(q,'linarith [L23]',{'L23':dict(**b,id='L23')})
        require(c['ok'] and c['semantic']==['L23'],'invalid chain')
        d=w.verify(q,'linarith [L11]',{})
        require(not d['ok'],'invisible alias')
        report=dict(base_fixtures=len(initial),subproof_regression=a,private=b['semantic'],nested=c['semantic'],hidden=d['ok'],ok=True)
        put(ROOT/'logs/fixtures_exact.json',report)
        print(report)
if __name__=='__main__':test()
