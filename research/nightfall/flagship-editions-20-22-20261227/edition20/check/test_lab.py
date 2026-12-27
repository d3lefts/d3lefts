"""UI smoke tests and all 22 boundary experiments, without external traffic."""
from playwright.sync_api import sync_playwright
from pathlib import Path
import shutil,os
r=Path(__file__).resolve().parent.parent
with sync_playwright() as p:
    b=p.chromium.launch(executable_path=os.environ.get('CHROME_BIN') or shutil.which('chromium'),headless=True)
    a=b.new_page(); faults=[]
    a.on('pageerror',lambda e:faults.append(str(e)))
    a.route('**/*',lambda f:f.continue_() if f.request.url.startswith('file:') else f.abort())
    a.goto((r/'lab/NIGHTFALL_Observation_Lab_20.html').as_uri())
    for w,h in [(1280,1080),(384,846),(320,756)]:
        a.set_viewport_size({'width':w,'height':h})
        assert a.evaluate('document.documentElement.scrollWidth <= window.innerWidth')
        assert a.inner_text('#p1')=='25' and a.inner_text('#p0')=='21'
        if os.getenv('LAB_SCREENSHOTS'):a.screenshot(path=os.environ['LAB_SCREENSHOTS']+'/lab%d.png'%w,full_page=True)
    a.locator('#menu button').first.click()
    assert a.inner_text('#left')=='24 / 25'
    a.locator('#menu button').first.click()
    a.locator('#s').fill('0');a.locator('#t').fill('3')
    assert a.inner_text('#p1')=='25'
    a.locator('#t').fill('11')
    assert a.inner_text('#p1')=='∞' and not a.is_visible('#panel')
    goals=[3,6,9,12,15,18,25,30,35,42,51,60,69,78,87,96,105,114,123,132,159,177]
    for n,goal in enumerate(goals,1):
        a.click('button[data-q="%d"]'%n)
        assert a.inner_text('#p1')==str(goal) and a.locator('#menu button').count()==goal
        assert a.inner_text('#gap')==str(n) and a.inner_text('#covered')=='73 / 73'
        if n!=1:a.click('#safe')
        assert a.inner_text('#gap')=='1' and a.inner_text('#covered')=='73 / 73'
        a.click('#kill')
        assert a.inner_text('#gap')=='0' and a.inner_text('#covered')!='73 / 73' and 'No decoder' in a.inner_text('#status')
        if n==7:
            assert {t for t in a.locator('[data-mask][aria-pressed="true"]').all_text_contents()}==set('1234679 1345679 123489 1234789 1235789 1236789 1346789'.split())
            print('PASS exact worked example on page 16')
        a.click('#clear')
        assert a.inner_text('#gap')==str(n) and a.inner_text('#covered')=='73 / 73'
    assert not faults,faults
    print('PASS visual widths 320, 384, 1280, block toggles, replacement and infeasibility controls')
    print('PASS 22 exact purchases, survival at q-1 losses, obstruction at q selected losses, restoration')
    b.close()

