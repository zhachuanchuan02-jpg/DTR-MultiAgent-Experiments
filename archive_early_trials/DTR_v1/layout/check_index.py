"""Local rendering test. No live model, browser login, link navigation or remote script."""
import sys,os,argparse
from pathlib import Path
from playwright.sync_api import sync_playwright
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'design'))
from make_plan import plan
p=argparse.ArgumentParser()
p.add_argument('--chrome',default='/Applications/Google Chrome.app/Contents/MacOS/Google Chrome')
p.add_argument('--qa',type=Path)
a=p.parse_args()
def counts(full):
    n=lambda ph,**kw:len(plan('count',ph,full_off=full,**kw))
    main=12*(1200+600*n('P2'));shared=main+120*12*(n('P2',bridge=True)-n('P2'))
    code=12*(1055+600*n('P2'))
    return [12*(4+2*n('tiny')),12*(12+6*n('P0')),12*(96+40*n('P1')+8*n('P1',dense=True)),
            main,shared,code,2*shared+2*code]
with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=a.chrome,headless=True,args=['--disable-background-networking','--disable-sync'])
    t=browser.new_page(viewport={'width':1090,'height':790},locale='zh-CN')
    t.set_default_timeout(6500)
    errors=[]
    t.on('pageerror',lambda x:errors.append(str(x)))
    t.route('https://**/*',lambda r:r.abort());t.route('http://**/*',lambda r:r.abort())
    t.goto((root/'output/evidence.html').as_uri(),wait_until='load')
    def png(name):
        if a.qa:
            a.qa.mkdir(exist_ok=True,parents=True);t.screenshot(path=str(a.qa/(name+'.png')))
    def nav(page):
        t.locator('nav a[href="#'+page+'"]').click()
        t.locator('nav a[href="#'+page+'"][aria-current]').wait_for()
    def count(n):assert t.locator('details').count()==n,(t.url,n,t.locator('#count').text_content(),errors)
    def mobile():
        t.set_viewport_size({'width':375,'height':830})
        assert t.evaluate("document.documentElement.scrollWidth<=window.innerWidth+1"),t.url
        t.set_viewport_size({'width':1090,'height':790})
    def prices(full):
        q=t.locator('tr td:nth-child(4)').all_text_contents()
        assert [int(v.replace(',','')) for v in q]==counts(full),q
        print('Price tool checked against actual schedules',full,counts(full))
    count(27);t.locator('summary').first.click();png('matrix');mobile()
    t.locator('#filter').select_option(index=4);count(2)
    t.locator('#reset').click();t.locator('#search').fill('Raffi');count(1)
    nav('sources');count(72);t.locator('#filter').select_option(index=5);count(61)
    t.locator('#reset').click();t.locator('#search').fill('2609.05279');count(2);t.locator('summary').first.click();mobile()
    nav('ams');count(23);assert t.locator('.amarker').count()==86 and t.locator('.amarker.ok').count()==23
    for i,n in enumerate([23,5,17,1,5,9,14]):
        t.locator('#filter').select_option(index=i);count(n)
    t.locator('#filter').select_option(index=1);t.locator('summary').first.click();png('ams');mobile()
    nav('budget');prices(False);png('budget');mobile()
    t.locator('.parameters select').select_option(index=1);prices(True)
    f=t.locator('.parameters input').nth(3);f.fill('0');assert t.locator('table').count()==0
    t.locator('.reset').click();prices(False)
    print('Index smoke test',errors)
    browser.close()
    assert not errors

