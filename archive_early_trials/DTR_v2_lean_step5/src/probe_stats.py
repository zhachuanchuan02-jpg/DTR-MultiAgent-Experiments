"""Budget settings on 12 matched initial requests; all statements are descriptive."""
import numpy as np, csv
from evidence import read,ROOT,require,put,write_table,defaultdict,Counter
from group_facts import read_csv
from cap_plan import load
from cap_probe import verify_jobs
from pilot import selected
from metrics import facts
def totals(rowset):
    request_count=len(rowset)
    summary={k:sum(a[k] for a in rowset) for k in ('length','body','full','lemma','action','input','cached','output','tokens','reasoning')}
    charges=sum(a['cny'] for a in rowset)
    return dict(**summary,n=request_count,cny=round(charges,6),avg_cny=round(charges/request_count,6),
                exposure=sum(a['independent_arms'] for a in rowset),
                unique_inputs=len(set((a['q'],a['seat']) for a in rowset)),
                avg_s=round(np.mean([a['latency'] for a in rowset]),3),
                p90_s=round(np.quantile([a['latency'] for a in rowset],.9),3))
def inspect():
    plan=load();qs={a['id']:a for a in selected()[0]}
    bykey={(r['q'],r['arm'],int(r['round']),int(r['seat'])):r for r in read_csv('calls.csv')}
    cases=[]
    stats={}
    for i in plan['trials']:
        for c in plan['ordinary_controls']+['cap_low','cap_medium']:
            extended=c.startswith('cap_')
            if extended:verify_jobs(qs[i],c,plan)
            d=read(ROOT/'logs'/('cap_judgments' if extended else 'runs')/i/(c+'.json'))
            name=c if extended else 'control'
            for j,e in enumerate(d['events'][:4],1):
                r=bykey[i,c,4,j]
                require(r['req_sha']==plan['trials'][i][name if extended else 'base'][j-1],'unexpected setting')
                cases.append(dict(q=i,seat=j,setting=name,run=c,r=4,req_sha=r['req_sha'],
                    length=int(e['finish']=='length'),body=int(e['attempted']),action=int(e['has_action']),
                    full=int(e['verified']),lemma=int(facts(e)),input=int(r['input']),cached=int(r['cache']),
                    output=int(r['output']),reasoning=int(r['reasoning']),tokens=int(r['tokens']),latency=float(r['latency_s']),
                    cny=float(r['cny']),basis=r['call_basis'],independent_arms=int(extended)))
    require(len(cases)==60,'wrong number of pilot exchanges')
    for g in ('control','cap_low','cap_medium'):
        data=[r for r in cases if r['setting']==g]
        stats[g]=dict(overall=totals(data),by_question={i:totals([r for r in data if r['q']==i]) for i in plan['trials']})
        print(g,{k:v for k,v in stats[g]['overall'].items() if k in ('n','length','body','full','lemma','cny','avg_s')})
    rows=[]
    for q in plan['trials']:
        for j in range(1,5):
            these=[r for r in cases if r['q']==q and r['seat']==j]
            require(len(these)==5,'missing setting')
            for item in ['body','length','full','lemma','output','reasoning','latency','cny']:
                levels={k:float(np.mean([r[item] for r in these if r['setting']==k])) for k in stats}
                rows.append(dict(q=q,seat=j,quantity=item,**levels,low_minus_base=levels['cap_low']-levels['control'],
                                 medium_minus_low=levels['cap_medium']-levels['cap_low']))
    out=dict(settings=stats,ordinary_comparison_calls=36,new_calls=24,matched_base_inputs=12,
             budget_basis='control = proportional share of regular arms; already included in billed total')
    write_table('cap_responses.csv',cases);write_table('cap_diffs.csv',rows)
    put(ROOT/'analysis/cap_summary.json',out)
    return out
if __name__=='__main__':inspect()
