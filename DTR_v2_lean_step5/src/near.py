"""Public endpoints only. Record access status/metadata, not full returned HTML."""
from pathlib import Path
import urllib.request as u, urllib.parse as p, hashlib,json,datetime,concurrent.futures
from bs4 import BeautifulSoup
title='Evaluating Convention Resilience in LLM-Based Agentic Systems under Memory Disruption and Agent Turnover'
rr='Replace or Repair? Isolating Handover Value in Stalled Agents'
urls={'AMS':'https://agent-sciences.org/blog/ams/', 'CASCON':'https://conf.researchr.org/details/cascon-2026/cascontechnical-papers2026/1/Evaluating-Convention-Resilience-in-LLM-Based-Agentic-Systems-under-Memory-Disruption','OR':'https://openreview.net/forum?id=rBf29ZC7f7','ORpdf':'https://openreview.net/pdf?id=rBf29ZC7f7','ORapi':'https://api2.openreview.net/notes?id=rBf29ZC7f7','RRindex':'https://acceptodds.com/papers/iclr2027-35809'}
for x,t in [('Atf',title),('RR',rr)]:
    urls[x+'Crossref']='https://api.crossref.org/works?query.title='+p.quote(t)+'&rows=5&select=title,DOI,link'
    urls[x+'OpenAlex']='https://api.openalex.org/works?filter=title.search:'+p.quote(t)+'&per_page=5'
def check(i):
    name,url=i
    r=dict(url=url,utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
    try:
        with u.urlopen(u.Request(url,headers={'User-Agent':'ResearchDataQuality/1.0'}),timeout=25) as f:
            b=f.read();r.update(status=f.status,length=len(b),sha256=hashlib.sha256(b).hexdigest(),content_type=f.headers.get_content_type())
        if b.startswith(b'%PDF'): Path('data/'+name+'.pdf').write_bytes(b)
        elif 'json' in r['content_type']:
            d=json.loads(b)
            if name=='ORapi':
                r['n']=len(d['notes'])
                if r['n']:r['fields']=list(d['notes'][0]['content'])
            else:
                t=title if 'Atf' in name else rr
                r['matches']=[(x['title'],x.get('DOI',x.get('doi'))) for x in (d['results'] if 'results' in d else d['message']['items']) if t.lower()[:30] in str(x.get('title')).lower()]
        else:
            s=BeautifulSoup(b,'html.parser');r['title']=s.title.get_text(strip=True)[:170] if s.title else None
            r['pdf_links']=[x['href'].split('#')[0] for x in s.find_all('a',href=True) if any(w in x['href'] for w in ('/pdf','.pdf','doi.org'))][:6]
            if name=='AMS':print([t.get_text(strip=True)[:80] for t in s.select('h2,h3')][:15])
    except Exception as e:r.update(status=getattr(e,'code',type(e).__name__))
    print(name,r.get('status'),r.get('title',''),r.get('matches',''),r.get('pdf_links',''))
    return name,r
if __name__=='__main__':
    with concurrent.futures.ThreadPoolExecutor(5) as t: d=dict(t.map(check,urls.items()))
    Path('docs/near_access.json').write_text(json.dumps(d,ensure_ascii=False,indent=2))
