"""Integrity and cross-table checks for the published, offline v1.0 directory. Standard library only."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import csv, json, re
root=Path(__file__).resolve().parents[1]
def test(condition,message):
    if not condition:raise ValueError(message)
def text(q):return (root/q).read_text(encoding='utf8')
def obj(q):return json.loads(text(q))
def gethash(p):return sha256(p.read_bytes()).hexdigest()
def table(name):
    with (root/name).open(encoding='utf-8-sig',newline='') as f:
        t=list(csv.DictReader(f))
    test(all(None not in r and None not in r.values() for r in t),'CSV syntax '+name)
    return t
def ev(n):return table('evidence/'+n+'.csv')
def audit():
    manifest=text('SHA256SUMS').splitlines()
    seen=set()
    for line in manifest:
        h,file=line.split('  ',1)
        p=(root/file).resolve()
        test(p.is_relative_to(root) and p.is_file() and file not in seen and gethash(p)==h,'missing, changed or repeated file '+file)
        seen.add(file)
    print('PASS: original artifact digests',len(seen))
    for a in ['ams_23','ams_86','ams_answer_review','sources','formal_frame','overlap_matrix']:
        test('evidence/'+a+'.csv' in seen,'missing evidence')
    m=obj('checks/numeric/manifest.json')
    for current in m['input_artifacts']+m['outputs']:
        test(gethash(root/current['path'])==current['sha256'],'numerical manifest mismatch')
    test(all(x['passed']for x in m['checks']),'numerical run check')
    r=ev('ams_23');t=ev('ams_86');a=ev('ams_answer_review')
    test((len(r),len(t),len(a))==(23,86,86),'AMS sizes')
    test([sum(int(x[f])for x in r)for f in ('lone_first','lone_any','one_team','live_match','solved')]==[4,8,13,17,18],'AMS summary')
    test([sum(int(x['match_order'])<=j for x in r) for j in [1,2,3]]==[5,11,18],'archive order')
    test([x['assigned_sha256']for x in a]==[x['assigned_sha256']for x in t],'notes alignment')
    for row in r:
        group=[y for y in a if y['month']==row['month'] and y['problem']==row['problem']]
        test([y['rank']for y in group if int(y['assigned_equivalent'])]==[row['match_order']],'answer notes')
    test(all(x['published_sha256']==x['regenerated_sha256'] for x in ev('ams_rebuild_digests')),'published tables')
    test(len(text('evidence/ams_inputs.sha256').splitlines())==737,'AMS input count')
    print('PASS: AMS denominators, record order, answer notes, paired summary')
    m=ev('overlap_matrix');copies=ev('sources')
    test(len(m)==27 and len(copies)==72 and sum(bool(r['pdf_sha256']) for r in copies)==61,'publication ledger')
    test(all(r['reading_scope']for r in copies),'missing reading scope')
    logs=ev('search_log');hits=ev('search_hits')
    test((len(logs),len(hits),len(set(x['url']for x in hits)))==(138,2027,1689),'search counts')
    test(set(x['id']for x in hits)<=set(x['id']for x in logs),'unknown query')
    ar=ev('arxiv_screen')
    test(len(ar)==455 and len(set(re.sub('v[0-9]+$','',x['arxiv_returned'])for x in ar))==450,'arXiv frame')
    f=ev('formal_frame')
    test(len(f)==5560 and len(set(r['source_id'] for r in f))==5560 and set(r['status'] for r in f)=={'UNSCREENED'},'formal frame')
    test(sum(r['sorry_token']=='1' for r in f)==4 and sum(r['informal_group_size']!='1'for r in f)==198,'screen flags')
    test(Counter(x['phase'] for x in table('design/candidate_frame.csv'))=={'P0':12,'P1':96,'hold':136},'Valid split')
    print('PASS: query rows, publication sources, preview and main candidate frames')
    md='\n\n'.join(text('src/'+n+'.md').strip()for n in obj('src/order.json'))+'\n'
    test(md==text('output/report.md'),'manuscript assembly')
    test(len(re.findall(r'^## ',md,re.M))==63,'number of numbered sections')
    for name in ['output/evidence.html','output/report.html']:
        page=text(name)
        test('__DATA__' not in page and 'FORMULA0END' not in page and 'src="http' not in page,'HTML completeness')
    for pdf in ['DTR_研究报告_v1.0.pdf','DTR_预注册草案_v1.0.pdf']:
        b=(root/'output/pdf'/pdf).read_bytes()
        test(b.startswith(b'%PDF-') and b.rstrip().endswith(b'%%EOF'),'PDF container')
    for p in ['findings','reconciliation']:
        test(obj('checks/referee/v1/'+p+'.json')['manuscript_sha256']==gethash(root/'output/report.md'),'review version')
    print('PASS: document assembly, HTML, PDF containers and review version')
if __name__=='__main__':audit()

