from common import *
from bs4 import BeautifulSoup
from tables import table
from collections import Counter
if __name__=='__main__':
    assert __debug__ and read(ROOT/'STAGE2_CLOSED')['closed']
    path=ROOT/'figures/family_browser.html'
    soup=BeautifulSoup(path.read_text(),'html.parser')
    assert not soup.select('script, [src], [href], iframe, object, form')
    css=soup.style.string;rule=next(x for x in css.split('}')if x.strip().startswith('input#rescue')).split('{')[0]
    visible={};book={k['id']:k for k in table(ROOT/'analysis/family_outcomes.csv')}
    arms='on0 on1 on2 on3 on4 off0 off2 off4'.split()
    labels={t['for']:t.text for t in soup.select('label')}
    ids=[u.text for u in soup.select('summary .id')];assert ids==list(book)
    for q,item in zip(ids,soup.select('details')):
        first=item.select('summary > b')
        assert len(first)==8
        rep=item.select('article div.grid > b[aria-label]')
        assert len(rep)in [0,8]
        for p,z in [('r',rep),('',first)]:
            for a,b in zip(arms,z):
                assert b.text==('✓'if book[q][p+a]=='1'else '—')
                assert ('changed'in b['class'])==bool(p and book[q][p+a]!=book[q][a])
    for k in labels:
        for u in soup.select('input'):u.attrs.pop('checked',None)
        soup.find(id=k)['checked']=''
        hidden={u.select_one('.id').text for u in soup.select(rule)}
        expected=set(ids)
        if k=='rescue':expected={q for q,z in book.items()if z['on2']>max(z['on0'],z['on4'])}
        if k=='loss':expected={q for q,z in book.items()if z['on2']<max(z['on0'],z['on4'])}
        if k=='rep':expected={q for q,z in book.items()if z['ron0']}
        if k=='diff':expected={q for q,z in book.items()if z['on2']!=z['off2']}
        if k=='strict':expected={t['id']for t in read(ROOT/'data/groups.json')if t['strict']}
        if k=='flip':expected={q for q,z in book.items()if z['ron0']and any(z['r'+a]!=z[a]for a in arms)}
        assert set(ids)-hidden==expected and int(labels[k].split()[-1])==len(expected)
        visible[k]=len(expected)
    put(ROOT/'analysis/matrix_check.json',dict(ok=True,sha256=fhash(path),filters=visible,cells=384,mode='static DOM / CSS matching',external_resources=0))
    print('Verified CSS matches, cell values and markers',visible)
