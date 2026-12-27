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
 p.goto(Path('NIGHTFALL_Certificate_Lab_22.html').resolve().as_uri())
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
 b.close()
print('PASS 484 demands, 1452 menus, direct witness incidence, statuses and four viewport widths')

