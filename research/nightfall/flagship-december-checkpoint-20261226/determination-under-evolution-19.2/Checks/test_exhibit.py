"""Offline UI smoke test with exact rational comparison on every slider stop."""
from pathlib import Path
from playwright.sync_api import sync_playwright
from fractions import Fraction as Q
import os,shutil
if not __debug__:raise RuntimeError('Enable assertions')
with sync_playwright() as p:
    browser=p.chromium.launch(executable_path=os.environ.get('CHROME_BIN') or shutil.which('chromium'),headless=True)
    tab=browser.new_page()
    faults=[]
    tab.on('pageerror',lambda e:faults.append(str(e)))
    tab.route('**/*',lambda r:r.continue_() if r.request.url.startswith('file:') else r.abort())
    tab.goto(Path('Exhibit/NIGHTFALL_Nine_Sites.html').resolve().as_uri())
    for w,h in [(1170,830),(375,840),(320,700)]:
        tab.set_viewport_size(dict(width=w,height=h))
        assert tab.evaluate('document.documentElement.scrollWidth<=window.innerWidth')
        if os.getenv('NINE_SCREENSHOTS'):
            tab.screenshot(path=os.getenv('NINE_SCREENSHOTS')+f'/nine-{w}.png',full_page=True)
    tab.get_by_text("Half retention",exact=True).click()
    assert tab.locator('#low').inner_text()=='-25/96' and tab.locator('#high').inner_text()=='17/32'
    tab.get_by_text("Widest gap",exact=True).click()
    assert tab.locator('#middle').inner_text()=='1/9'
    tab.select_option('#sites',value='7')
    assert tab.locator('#value').inner_text()=='28/45'
    rows=tab.evaluate("""()=>Array.from({length:541},(_,j)=>{
      by("noise").value=j; updateNoise();
      return Array.from(by("rows").rows,r=>r.cells[1].textContent)})""")
    for j,row in enumerate(rows):
        q=Q(j,540)
        # Invert each extremal distance line from page 8 of the note.
        d=Q(4,3)
        caps=[d]*4+[Q(8,9)+2*q]*2+[4*q,min(4*q,(2*q+Q(8,9))*4/5),min(4*q,2*q+Q(4,9)),8*q/3]
        assert [Q(x) for x in row]==[min(d,y)/2 for y in caps]
    vals=tab.evaluate("""()=> Array.from({length:193},(_,j)=>{
        by("mean").value=j-48;updateMean();return ["low","middle","high"].map(k=>by(k).textContent)})""")
    for j,row in enumerate(vals):
        a=Q(j-48,144)
        x,y,z=map(Q,row)
        assert x==max(-(1+9*a)/6,(3*a-1)/2) and z==(1+a)/2 and y==(x+z)/2
    tab.locator('#strip').click()
    assert tab.locator('#tv').inner_text()=='0'
    tab.locator('#target').click()
    assert tab.locator('#tv').inner_text()=='4/9'
    tab.locator('#full').click()
    assert tab.locator('#tv').inner_text()=='1'
    tab.locator('#cell0').click()
    assert tab.locator('#sitecount').inner_text()=='8'
    tab.locator('#none').click()
    assert tab.locator('#tv').inner_text()=='0'
    shown=tab.evaluate("""()=>Array.from({length:512},(_,i)=>{
        region(i);return [by("tv").textContent,by("terms").textContent]})""")
    from itertools import permutations
    supports=[511-sum(1<<(3*i+j) for i,j in enumerate(p)) for p in permutations(range(3))]
    # Trace distances via the independently calculated local character types.
    for S,(tv,t) in enumerate(shown):
        count=sum((x&S)==x for x in supports)
        assert int(t)==count
        assert Q(tv)=={0:Q(0),1:Q(4,9),2:Q(4,9),6:Q(1)}[count]
    assert sum(Q(tv)==0 for tv,t in shown)==478
    tab.locator('#nine').click()
    assert 'less accurate' in tab.locator('#optimal').inner_text()
    tab.locator('#clean').click()
    assert tab.locator('#optimal').inner_text()=='Optimal selection'
    tab.locator('#moderate').click()
    tab.locator('#parallel').click()
    assert tab.locator('#optimal').inner_text()=='Optimal selection'
    tab.locator('#pick1').click()
    assert 'less accurate' in tab.locator('#optimal').inner_text()
    tab.locator('#saturated').click()
    assert tab.locator('#best478').inner_text()=='2/3'
    tab.locator('[data-e="180"]').click()
    for promise in ['both','sep','code','all']:
        tab.select_option('#state',value=promise)
        assert tab.locator('#value').inner_text()==('0' if promise=='both' else '28/45')
        assert tab.evaluate('document.documentElement.scrollWidth<=window.innerWidth')
    for id,expected in [('zeroCost',['3','9','9']),('tinyCost',['3','3','12']),
                           ('oneBad',['9','9','9']),('break',['—','—','—'])]:
        tab.locator('#'+id).click()
        assert [tab.locator('#'+k).inner_text() for k in ['mincount','bestcount','bestprice']]==expected
        assert tab.evaluate('document.documentElement.scrollWidth<=window.innerWidth')
    print("PASS exact, noisy, corrupted and infeasible price presets")
    assert not faults,faults
    print("PASS 512 exact sign distances, layout controls, four promises and narrow-screen interactions")
    print("PASS",browser.version,"offline. Three widths, 193 mean records, 5410 error labels, presets and selector")
    browser.close()

