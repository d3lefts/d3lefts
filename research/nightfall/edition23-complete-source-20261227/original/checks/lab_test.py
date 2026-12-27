"""Browser check of all three experiments at every demand. Only local files."""
from playwright.sync_api import sync_playwright
from pathlib import Path
import shutil,os,csv,sys
if not __debug__:raise RuntimeError('Assertions required')
os.chdir(Path(__file__).resolve().parents[1])
data=list(csv.DictReader(open('tables/two_grids.csv')))
with sync_playwright() as pw:
 b=pw.chromium.launch(executable_path=os.environ.get('CHROME_BIN') or shutil.which('chromium'),args=['--no-sandbox'])
 p=b.new_page(viewport={"width":1170,"height":1050},offline=True)
 errors=[]
 p.on('pageerror',lambda e:errors.append(str(e)))
 p.goto(Path('NIGHTFALL_Certificate_Lab_23.html').resolve().as_uri())
 assert not errors,errors
 assert p.locator('#price').text_content()=='603'
 assert p.locator('.used').count()==27
 for viewport in (1170,390,320,768):
  p.set_viewport_size({'width':viewport,'height':960})
  assert p.evaluate('document.documentElement.scrollWidth<=innerWidth'),viewport
  if '--preview' in sys.argv and viewport in (1170,390):
   p.screenshot(path='lab'+str(viewport)+'.png',full_page=True)
 p.get_by_text('Hide a failure',exact=True).click()
 assert p.locator('#pstatus').text_content()=='Pass'
 assert p.locator('#status').text_content()=='Fail'
 p.locator('.point').nth(3).click()
 assert 'columns 10' in p.locator('#reading').text_content()
 p.locator('#less').click()
 assert p.locator('#size').text_content()=='602'
 rows=p.evaluate("""() => {
   let output=[];
   for (let i=1;i<=484;i++){
    for(let m of ['ok','less','miss']){
     mode=m;q=i;update();
     let d=current.w;
     let ex=all.reduce((s,x)=>s+Math.max(0,x.filter(t=>d[t]).length-1),0);
     let records=current.hit;
     output.push([i,m,current.price,current.h,current.N,el('status').textContent,el('pstatus').textContent,ex,
       records.filter(n=>n<i).length]);
    }
   }return output;
 }""")
 assert len(rows)==1452
 for i,m,price,h,N,res,short,ex,count in rows:
  r=data[i-1]
  assert (price,h)==(int(r['price']),int(r['min_price_pairs']))
  assert N=={'ok':price,'less':price-1,'miss':478**2-485+i}[m]
  assert (res=='Pass')==(m=='ok')
  assert (short=='Pass')==(m=='ok' or (m=='miss' and h<81))
  assert price==h*i-ex
  assert count=={'ok':0,'less':81//h,'miss':1}[m]
 assert not errors,errors
 for v in (1170,390,320,768):
  p.set_viewport_size({'width':v,'height':960})
  for r in (1,2,1003519,1003520,271828):
    if r==271828:
        p.fill('#rr',str(r));p.locator('#rr').press('Enter');p.locator('#rr').blur()
    else:p.locator(f'[data-r="{r}"]').click()
    assert p.evaluate('document.documentElement.scrollWidth<=innerWidth'),(v,r)
    assert p.locator('#q5').text_content()==f'{319488+r:,}'
    assert p.locator('#p5').text_content()==f'{216981504+2187*r:,}'
    assert p.locator('#w5').text_content()=={1:'4,373',1003520:'2,673'}.get(r,'4,374')
    for i in range(10):
        p.select_option('#proj',index=i)
        assert p.locator('#cells5 .alone').count()=={1:1,1003520:7}.get(r,0)
  if '--preview' in sys.argv and v in (1170,390):
    p.locator('[data-r="1003520"]').click()
    p.locator('#five').screenshot(path='five'+str(v)+'.png')
 for a in range(3):
  for t in range(3):
   p.select_option('#tritA',str(a));p.select_option('#tritB',str(t))
   safe=' or '.join(str(i) for i in range(3) if i not in {a,t})
   assert p.locator('#tritAnswer').text_content().endswith('· '+safe)
 assert not errors,errors
 print("PASS 200 projection views across four widths and all 9 two-trit receipts")
 from math import comb
 for n in (4,5,6,19,99,120):
  for u in (1,3,8):
   p.evaluate("([u,n])=>{el('sq').value=u;el('sn').value=n;showStar()}",[u,n])
   m=n//2+1
   assert p.locator('#starBefore').text_content()==f'{comb(n,m-2)+m:,}'
   assert p.locator('#starAfter').text_content()==str(m-1)
   assert p.locator('#starGrid .core').count()==u*min(m,7)
   assert p.evaluate('document.documentElement.scrollWidth<=innerWidth')
 for sz in (1170,390,320,768):
  p.set_viewport_size({'width':sz,'height':960})
  p.locator('[data-s="1,99"]').click()
  assert p.evaluate('document.documentElement.scrollWidth<=innerWidth')
  p.locator('[data-s="3,6"]').click()
  assert p.locator('#starBefore').text_content()=='19'
  assert p.locator('#starAfter').text_content()=='3'
  if '--preview' in sys.argv and sz in (1170,390):p.locator('#star').screenshot(path='star'+str(sz)+'.png')
 assert not errors,errors
 print('PASS 18 exact shared-core examples and 4 responsive layouts')
 b.close()
print('PASS 484 demands, 1452 menus, direct witness incidence, statuses and four viewport widths')

