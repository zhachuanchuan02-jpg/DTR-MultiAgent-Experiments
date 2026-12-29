"""Paired DTR v1 analysis. Use a reconciled complete outcomes CSV and the independent eligible roster.
Not a verifier. No imputation. P2 primary inference assumes one independent, identically drawn prefix per family.
Run with --phase P1 for descriptive multi-block estimates, P2 for a single confirmatory cell.
"""
from pathlib import Path
from collections import defaultdict
from allocate import read_lock
import csv,json,sys,argparse
import numpy as np
from scipy.stats import binom,beta
from make_plan import ensure, mask_for, recompose, aggregate, plan, SUBSETS

def holm(values):
    order=sorted(values,key=values.get)
    out={};running=0.
    for i,key in enumerate(order):
        running=max(running,(len(order)-i)*float(values[key]))
        out[key]=min(1.,running)
    return out
def pval(w,l):
    return float(binom.sf(w-1,w+l,.5)) if w+l else 1.
def cp(x,n,alpha):
    return (float(beta.ppf(alpha/2,x,n-x+1)) if x else 0.,
            float(beta.ppf(1-alpha/2,x+1,n-x)) if x<n else 1.)
def primary(x,ci_alpha=.05):
    n=len(x);diffs={};ps={}
    ensure(x.shape==(n,5) and n>0 and np.all((x==0)|(x==1)),'single binary block expected')
    for a in range(5):
        for b in range(5):
            if a==b:continue
            w=int(np.count_nonzero(x[:,a]>x[:,b]));l=int(np.count_nonzero(x[:,b]>x[:,a]))
            ps[a,b]=pval(w,l)
            lp,up=cp(w,n,ci_alpha/20);lm,um=cp(l,n,ci_alpha/20)
            diffs[f'{a}-{b}']=dict(wins=w,losses=l,ties=n-w-l,risk_diff=(w-l)/n,p_one_sided=ps[a,b],
                                  simultaneous_ci=[lp-um,up-lm])
    iut={k:max(ps[k,0],ps[k,4]) for k in (1,2,3)}
    adj=holm(iut);passed=[k for k in (1,2,3) if adj[k]<=.05]
    adjacent=holm({(a,b):p for (a,b),p in ps.items() if abs(a-b)==1})
    strict=[j for j in passed if all(adjacent[i+1,i]<=.05 if i<j else adjacent[i,i+1]<=.05 for i in range(4))]
    candidates=[j for j in range(5) if not any(diffs[f'{a}-{j}']['simultaneous_ci'][0]>0 for a in range(5) if a!=j)]
    practical=[j for j in passed if all(diffs[f'{j}-{e}']['simultaneous_ci'][0]>.05 for e in [0,4])]
    return dict(directed_differences=diffs,intersection_union=iut,holm=adj,H3_doses=passed,
        shape_family_adjusted={f'{i}-{j}':p for (i,j),p in adjacent.items()},strict_peak=strict,
        strictly_increasing=all(adjacent[i+1,i]<=.05 for i in range(4)),
        strictly_decreasing=all(adjacent[i,i+1]<=.05 for i in range(4)),
        plausible_best=candidates,practical=practical,
        all_equivalent_5pp=all(min(z['simultaneous_ci'])>=-.05 and max(z['simultaneous_ci'])<=.05 for z in diffs.values()))
def compare_paths(z,b,m):
    # The pure-team projection diagnoses mixing. It is not a deployable policy.
    keep,reset,observed=(z[f'on.{b}.{a}'] for a in [0,15,m])
    ref=tuple((reset if (m>>i)&1 else keep)[i] for i in range(4))
    y,r,u=int(any(observed)),int(any(ref)),int(any(keep) or any(reset))
    return (r, r-int(any(keep)), r-int(any(reset)), y-r, y*(1-r), (1-y)*r,
            sum(i!=j for i,j in zip(observed,ref))/4, y*(1-u), (1-y)*u)
def load_data(path,roster,phase,full_off=False,allocation=None):
    rows=defaultdict(list);cells=set();sids=set()
    ids=[s.strip() for s in Path(roster).read_text(encoding='utf-8-sig').splitlines() if s.strip()]
    ensure(len(ids)==len(set(ids)) and len(ids)>0,'roster contains duplicate or no units')
    if allocation:
        assigned,engine,allocation_id=read_lock(allocation,ids,phase,full_off)
    else:assigned,engine,allocation_id=None,'fixed-example',None
    with open(path,encoding='utf-8-sig',newline='') as f:
        for r in csv.DictReader(f):
            ensure(r['status']=='ok','technical missingness requires bounds outside this complete-case script')
            ensure(len(r['slot_hits'])==4 and set(r['slot_hits'])<=set('01'),'slot_hits must retain four positions')
            ensure(r['cell'] and r['snapshot_id'] and r['family_id'],'missing identifier')
            cells.add(r['cell']);rows[r['family_id']].append(r)
    ensure(set(ids)==set(rows) and len(cells)==1,'incomplete or mixed independent units')
    totals=[];off=[];spill=[];first=[];rowsout=[];projections=[];first_off=[]
    for j,key in enumerate(ids):
        group=rows[key];snap={r['snapshot_id'] for r in group}
        ensure(len(snap)==1 and not sids.intersection(snap),'snapshot not one-to-one with family')
        sid=next(iter(snap));sids.add(sid)
        jobmap={r['job_id']:r for r in group}
        ensure(len(group)==len(jobmap),'duplicated jobs')
        if assigned:
            unit=assigned[key]
            ensure(unit['snapshot_id']==sid,'changed snapshot')
            expected=unit['jobs']
            anchor=lambda b,k:unit['draw']['masks'][b][k]
        else:
            expected=plan(sid,phase,dense=(phase=='P1' and j<8),bridge=('bridge.0' in jobmap),full_off=full_off)
            anchor=lambda b,k:mask_for(sid,b,k)
        ensure(set(jobmap)=={r['id'] for r in expected},'job list mismatch '+key)
        for e in expected:
            r=jobmap[e['id']]
            ensure((r['mode'],int(r['block']),int(r['g']),int(r['mask']))==
                   (e['mode'],e['block'],e['g'],e['mask']),'incorrect assignment')
        z={a:tuple(map(int,r['slot_hits'])) for a,r in jobmap.items()}
        y=lambda name:int(any(z[name]))
        means=[];isolated=[];external=[];project=[]
        for b in range(2 if phase=='P1' else 1):
            dense=(phase=='P1' and j<8 and b==0)
            by=[];sp=[];pb=[]
            for k in range(5):
                masks=SUBSETS[k] if dense else [anchor(b,k)]
                by.append(np.mean([y(f'on.{b}.{m}') for m in masks]))
                if 0<k<4:
                    pb.append(np.mean([compare_paths(z,b,m) for m in masks],axis=0))
                    sp.append(np.mean([np.mean([z[f'on.{b}.{m}'][i]-z[f'on.{b}.0'][i]
                                      for i in range(4) if not (m>>i)&1]) for m in masks]))
            means.append(by);external.append(sp);project.append(pb)
            if full_off:
                isolated.append([np.mean([y(f'off.{b}.{m}') for m in (SUBSETS[k] if dense else [anchor(b,k)])]) for k in range(5)])
            else:isolated.append(aggregate(recompose(z[f'off.{b}.0'],z[f'off.{b}.15'])))
        first.append([y(f'on.0.{anchor(0,k)}') for k in range(5)])
        first_off.append([y(f'off.0.{anchor(0,k)}') for k in range(5)] if full_off else isolated[0])
        totals.append(np.mean(means,axis=0));off.append(np.mean(isolated,axis=0))
        spill.append(np.mean(external,axis=0))
        projections.append(np.mean(project,axis=0))
        rowsout.append({a:y(a) for a in z if jobmap[a]['mode']!='normal'})
    return next(iter(cells)),*[np.array(t,float) for t in (totals,off,spill,first)],rowsout,np.asarray(projections),engine,allocation_id,np.asarray(first_off)
def describe(x,y,s,reps=10000):
    n=len(x)
    on=x.mean(axis=0);iso=y.mean(axis=0)
    labels=[f'{k}-{e}' for k in [1,2,3] for e in [0,4]]
    obs=np.stack([x[:,k]-x[:,e] for k in (1,2,3) for e in (0,4)],axis=1)
    interactions=obs-np.stack([y[:,k]-y[:,e] for k in (1,2,3) for e in (0,4)],axis=1)
    all_data=np.hstack([x,y,obs,interactions,s])
    rng=np.random.Generator(np.random.PCG64(20261214))
    samples=[]
    for start in range(0,reps,64):
        idx=rng.integers(0,n,size=(min(64,reps-start),n))
        samples.append(all_data[idx,:].mean(axis=1))
    samples=np.vstack(samples);ci=np.quantile(samples,[.025,.975],axis=0).T
    g=interactions.mean(axis=0)
    width=float(np.quantile(np.max(np.abs(samples[:,16:22]-g),axis=1),.95,method='higher'))
    return dict(n=n,on=on.tolist(),on_ci=ci[:5].tolist(),off=iso.tolist(),off_ci=ci[5:10].tolist(),
        paired_ci={v:ci[10+i].tolist() for i,v in enumerate(labels)},
        gamma={v:dict(estimate=float(g[i]),paired_sd=(float(np.std(interactions[:,i],ddof=1)) if n>1 else None),bootstrap_band=[float(g[i]-width),float(g[i]+width)])
                for i,v in enumerate(labels)},retained_spill=s.mean(axis=0).tolist(),
        spill_ci=ci[22:].tolist(),bootstrap_degenerate_columns=np.flatnonzero(np.ptp(samples,axis=0)<1e-15).tolist())
def bridge_description(x,extras,reps=10000):
    ix=[i for i,row in enumerate(extras) if 'bridge.0' in row]
    if not ix:return {'n':0}
    u=x[ix];v=np.asarray([[extras[i][f'bridge.{k}'] for k in range(5)] for i in ix],float)
    changes=np.diff(v,axis=1)-np.diff(u,axis=1)
    obs=changes.mean(axis=0);rng=np.random.Generator(np.random.PCG64(20261214))
    maxima=[]
    for offset in range(0,reps,64):
        idx=rng.integers(0,len(ix),size=(min(64,reps-offset),len(ix)))
        maxima.extend(np.max(abs(changes[idx].mean(axis=1)-obs),axis=1))
    width=float(np.quantile(maxima,.95,method='higher'))
    p,q=[primary(a,ci_alpha=.025)['plausible_best'] for a in (u,v)]
    return dict(n=len(ix),original=u.mean(axis=0).tolist(),with_card=v.mean(axis=0).tolist(),
                adjacent_shifts=obs.tolist(),bootstrap_bands=[[float(g-width),float(g+width)] for g in obs],
                zero_variation=np.flatnonzero(np.ptp(changes,axis=0)==0).tolist(),
                original_best_set=p,with_card_best_set=q,sets_disjoint=not bool(set(p)&set(q)),
                exploratory_if_fewer_than_120=len(ix)<120)
def analyse(path,roster,phase,full_off=False,allocation=None):
    cell,x,y,s,first,extras,proj,engine,key,first_off=load_data(path,roster,phase,full_off,allocation)
    out=dict(cell=cell,phase=phase,complete_families=len(x),description=describe(x,y,s))
    out['assignment']=dict(engine=engine,sha256=key)
    names=('projected','composition_minus_keep','composition_minus_reset','net_change','gain','loss',
           'share_of_slots_changed','rescue_vs_union','loss_vs_union')
    out['composition_diagnostic']={str(k):dict(zip(names,proj[:,k-1].mean(axis=0).tolist())) for k in (1,2,3)}
    for k in (1,2,3):
        ensure(np.allclose(proj[:,k-1,0]+proj[:,k-1,3],x[:,k]),'projection decomposition')
        ensure(np.all(proj[:,k-1,7]<=proj[:,k-1,4]+1e-10),'rescue accounting')
    if phase=='P2':
        out['main']=primary(x)
        out['verified_transfer']=bridge_description(x,extras)
        length=np.array([[x[i,0]]+[row[f'length.{k}'] for k in (1,2,3,4)] for i,row in enumerate(extras)])
        out['initial_length_control']={'rates':length.mean(axis=0).tolist(),
            'ordinary_minus_length_matched':(x-length).mean(axis=0).tolist()}
        union=np.maximum(x[:,0],x[:,4])
        out['path_diagnostic']={str(j):{'rescue':int(sum((x[:,j]==1)&(union==0))),
                                       'loss':int(sum((x[:,j]==0)&(union==1)))} for j in [1,2,3]}
        out['warning']='Confirmatory only for the preregistered main cell, iid family assumption and audited complete data.'
    else:
        upper={}
        n=len(first)
        for k in (1,2,3):
            for e in (0,4):
                d=int(np.sum(first[:,k]!=first[:,e]))
                upper[f'{k}-{e}']=(float(beta.ppf(.95,d+1,n-d)) if d<n else 1.)
        paired=first-first_off
        out['pilot_planning_gamma_sd']={f'{k}-{e}':(float(np.std(paired[:,k]-paired[:,e],ddof=1)) if n>1 else None)
                                      for k in (1,2,3) for e in (0,4)}
        out['pilot_discordance_upper_95']=upper
        out['pilot_planning_d']=max(.30,max(upper.values()))
        out['warning']='Pilot estimates only. No confirmatory tests.'
    out['diagnostic_means']={a:{'mean':float(np.mean([d[a] for d in extras if a in d])),
                                  'n':sum(a in d for d in extras)} for a in sorted(set().union(*(set(d) for d in extras)))}
    if engine!='SystemRandom':out['warning']='Design fixture only. No randomized assignment log from an actual study.'
    return out
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('input');parser.add_argument('roster');parser.add_argument('output')
    parser.add_argument('--full-off',action='store_true')
    parser.add_argument('--phase',required=True,choices=['P1','P2'])
    opt=parser.add_mutually_exclusive_group(required=True)
    opt.add_argument('--allocation',help='preregistered allocation JSON')
    opt.add_argument('--example',action='store_true',help='fixed design fixtures only')
    v=parser.parse_args();data=analyse(v.input,v.roster,v.phase,v.full_off,v.allocation)
    Path(v.output).write_text(json.dumps(data,indent=2,sort_keys=True,allow_nan=False)+'\n')
    print(v.phase,'n =',data['complete_families'],data['warning'])
