"""Independent plain-CLI printing of each directly named peer dependency.
It only reads already accepted proof blocks. No user prompts or suggestions.
"""
from clean_audit import *
from group_facts import read_csv
def run():
    edges=[e for e in read_csv('proof_dependencies.csv') if e['direct']=='1' and e['peer']=='1']
    found={k:(items,q,out) for k,kind,items,q,out in gather()}
    material=['import Mathlib','set_option autoImplicit false','set_option Elab.async false',
              'set_option maxHeartbeats 450000','set_option maxRecDepth 2000',
              'set_option linter.unusedVariables false','set_option pp.proofs true','set_option pp.fullNames true',
              'open scoped Real Nat Topology Polynomial BigOperators']
    results=[]
    for j,e in enumerate(edges):
        runrec=read(ROOT/'logs/runs'/e['id']/(e['arm']+'.json'))
        key='_'.join(e[k] for k in ['id','arm','r','seat','kind'])
        items,q,out=found[key]
        src='DtrLemma'+e['from_id'][1:]
        source=[a for a in items if a['name']==src]
        require(len(source)==1 and int(e['from_id'][1])<int(e['r']) and e['from_id'][2]!=e['seat'],'not a prior peer')
        t=next(y for y in runrec['events'] if y['round']==int(e['r']) and y['seat']==int(e['seat']))
        require(e['from_id'] in t['public_in'] and e['public']=='1','not on board')
        origin='prefix' if int(e['from_id'][1])<=3 else e['arm']
        parent=read(ROOT/'logs/runs'/e['id']/(origin+'.json'))
        parent_event=next(y for y in parent['events'] if 'L'+str(y['round'])+str(y['seat'])==e['from_id'])
        require(parent_event['shared'] and source[0]==parent_event['lemma']['items'][-1],'parent not shared as checked')
        msg=read(ROOT/'logs/calls'/e['id']/e['arm']/(str((int(e['r'])-1)%3+1)+'.'+e['seat']+'.json'))
        require(e['from_id']+' : '+source[0]['goal']+' [verified]' in msg['request']['messages'][1]['content'],'missing literal card')
        space='Edge'+str(j);goal=items[-1]['name']
        material+=['namespace '+space]
        for a in items:
            material.append('theorem '+a['name']+' '+q['binders']+' : '+a['goal']+' := by\n'+a['body'])
        material+=['#print '+goal,'#print axioms '+goal,'end '+space]
        results.append(dict(id=e['id'],arm=e['arm'],event=key,src=space+'.'+src,target=space+'.'+goal,
            from_goal=source[0]['goal'],to_goal=items[-1]['goal'],same_surface=source[0]['goal']==items[-1]['goal'],
            prior_source_sha=parent_event['lemma']['source_sha'],current_source_sha=out['source_sha'],message_sha=msg['request_sha']))
    require(len(results)>=1,'no accepted prior peer links')
    p=ENV/'Gate1Peer.lean';p.write_text('\n'.join(material)+'\n')
    require(not re.search(r'\b(?:sorry|admit|native_decide|unsafe|axiom|trustCompiler)\b',p.read_text()),'unsafe block')
    proc=subprocess.run([str(ENV/'runlean'),p.name],cwd=ENV,env={'HOME':str(Path.home()),'PATH':'/usr/bin:/bin','LANG':'en_US.UTF-8'},
        timeout=1200,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    raw=proc.stdout.decode();(ROOT/'logs/Gate1Peer.log').write_text(raw)
    for o in results:
        marker='theorem '+o['target']
        begin=raw.find(marker);end=raw.find("'"+o['target']+"' depends on axioms:",begin)
        term=raw[begin:end].split(':=',1)[-1]
        o['printed_reference']=bool(begin>=0 and end>begin and o['src'] in term)
    ok=proc.returncode==0 and 'sorry' not in raw and all(r['printed_reference'] for r in results)
    put(ROOT/'analysis/printed_dependencies.json',dict(ok=ok,links=results,source=fhash(p),log=sha(raw)))
    print('peer edges printed',[(r['event'],r['printed_reference']) for r in results])
    require(ok,'inspect printed proofs')
if __name__=='__main__':run()
