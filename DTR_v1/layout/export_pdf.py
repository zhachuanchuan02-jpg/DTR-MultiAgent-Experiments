"""Typeset local Markdown -> HTML via build.cjs, then print this self-contained HTML to PDF.
Use a local Chrome with CJK fonts. No network requests needed. Python 3.12, Playwright, PyMuPDF.
"""
import argparse,os,json,subprocess,statistics
from pathlib import Path
from playwright.sync_api import sync_playwright
import pymupdf as fitz
ap=argparse.ArgumentParser();ap.add_argument('--qa',type=Path);ap.add_argument('--chrome',default='/Applications/Google Chrome.app/Contents/MacOS/Google Chrome')
q=ap.parse_args()
root=Path(__file__).resolve().parents[1]
out=root/'output';(out/'pdf').mkdir(parents=True,exist_ok=True)
subprocess.run(['node',str(root/'layout/build.cjs')],check=True)
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=q.chrome,headless=True,args=['--disable-background-networking','--no-first-run','--disable-sync'])
    t=browser.new_page(viewport={'width':1270,'height':1450},locale='zh-CN');errors=[]
    t.on('pageerror',lambda a:errors.append(str(a)))
    t.route('http://**/*',lambda route:route.abort());t.route('https://**/*',lambda route:route.abort())
    t.goto((out/'report.html').as_uri(),wait_until='load')
    t.evaluate('document.fonts.ready')
    t.emulate_media(media='print');t.evaluate('document.fonts.ready')
    metrics=t.evaluate("window.fitPages()")
    more=t.evaluate("""()=>({toc:document.querySelector('.tocbox').getBoundingClientRect().bottom-document.querySelector('.toc .region').getBoundingClientRect().bottom,
    pages:document.querySelectorAll('.page').length, title:document.title,
    external:document.querySelectorAll('a[href^="http"]').length,
    math:document.querySelectorAll('.katex').length,
    broken:[...document.querySelectorAll('a[href^="#"]')].filter(a=>!document.getElementById(a.hash.slice(1))).map(a=>a.hash),
    fails:document.querySelectorAll('.katex-error').length,
    tables:document.querySelectorAll('table').length,
    marker:document.body.innerText.includes('FORMULA')})""")
    print('layout',more,'errors',errors[:3])
    print("tightest font",sorted([(x['size'],x['id']) for x in metrics])[:8],'whitespace(px)',sorted([(x['left'],x['id']) for x in metrics],reverse=True)[:7])
    flagged=[x for x in metrics if x['left']<0 or x['over']>2 or x['leaks']]
    print('flagged',len(flagged),str(flagged[:6])[:980])
    if q.qa:
        q.qa.mkdir(exist_ok=True,parents=True)
        (q.qa/'metrics.json').write_text(json.dumps(dict(metrics=metrics,more=more,errors=errors),ensure_ascii=False,indent=2))
    assert more['toc']<=1 and not flagged and len(metrics)==64 and more['pages']==66 and not (errors or more['marker'] or more['broken'] or more['fails'])
    target=out/'pdf'/'DTR_研究报告_v1.0.pdf'
    t.pdf(path=str(target),print_background=True,prefer_css_page_size=True,display_header_footer=False,outline=True,tagged=True,margin=dict(top='0',bottom='0',left='0',right='0'))
    # Render a separate copy for a self-contained two-page appendix.
    pre=out/'pdf'/'DTR_预注册草案_v1.0.pdf'
    t.evaluate("""()=>{
       document.querySelectorAll('nav,.page:not(#sA-1):not(#sA-2)').forEach(x=>x.remove());
       document.querySelectorAll('.foot .num').forEach((x,i)=>x.textContent='0'+(i+1)+'　/　02');
       document.querySelectorAll('a[href^="#"]').forEach(x=>x.removeAttribute('href'));
       document.querySelectorAll('.foot a').forEach(x=>x.textContent='多智能体推理中的私有记忆重置　/　未提交　/　2026.12.14');
       document.title='多智能体推理中的私有记忆重置 · 预注册草案 v1.0';
    }""")
    pm=t.evaluate("window.fitPages()")
    assert len(pm)==2 and all(x['left']>=0 and x['over']<=2 and not x['leaks'] for x in pm)
    t.pdf(path=str(pre),print_background=True,prefer_css_page_size=True,display_header_footer=False,outline=True,tagged=True,margin=dict(top='0',bottom='0',left='0',right='0'))
    t.emulate_media(media='screen')
    t.reload(wait_until='load');t.evaluate('document.fonts.ready')
    for sid in ['fraction','share']:
        original=t.locator('#'+sid+'Value').inner_text()
        t.locator('#'+sid).evaluate("(el)=>{el.value=73;el.dispatchEvent(new Event('input'))}")
        assert t.locator('#'+sid+'Value').inner_text()=='73%'
        t.locator('[data-default="'+sid+'"]').click()
        assert t.locator('#'+sid+'Value').inner_text()==original
    t.set_viewport_size({'width':390,'height':844})
    mob=t.evaluate("document.documentElement.scrollWidth-window.innerWidth")
    print('mobile overflow',mob)
    assert mob<=1 and not errors
    browser.close()
doc=fitz.open(target)
print('PDF',len(doc),'pages',target.stat().st_size,'bytes. Text count',sum(len(p.get_text()) for p in doc),'link count',sum(len(p.get_links()) for p in doc),'bookmarks',len(doc.get_toc()))
assert len(doc)==66
for i,page in enumerate(doc):
    assert len(page.get_text().strip())>90,(i+1,len(page.get_text()))
    assert 'FORMULA' not in page.get_text()
for page in doc:
    if page.number<1:continue
    data=page.get_text('blocks')
    if q.qa and page.number==1:(q.qa/'page_2_extract.txt').write_text(page.get_text())
    for b in data:
        if b[3]>page.rect.height-3 or b[0]<-3:print('block outside page',page.number+1,b[:4])
doc.close()
r=fitz.open(pre)
assert len(r)==2 and '预注册' in r.metadata['title']
assert all("未提交" in p.get_text() for p in r)
print("Registration",len(r),"pages",pre.stat().st_size,"bytes.")
r.close()
