"""Build the private synthesis and integrated reader from frozen local inputs."""
from pathlib import Path
from collections import Counter
from itertools import groupby
import json,math,csv,re,os,sys,hashlib
import pymupdf as fitz
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as met
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from matplotlib.textpath import TextPath
from matplotlib.path import Path as MP
from matplotlib.font_manager import FontProperties
import matplotlib
matplotlib.rcParams['mathtext.fontset']='stix'
os.chdir(Path(__file__).parent)
out=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path('build')
out.mkdir(exist_ok=True)
N=26
primary='materials/NIGHTFALL_Complete_Reader_20.pdf'
prio=['materials/NIGHTFALL_3adic_Priority.pdf','materials/NIGHTFALL_Future_Observation_Priority.pdf']
rr=json.load(open('register.json'))
DB={r['key']:r for r in rr}
order=['wyner','quadratic','fiber','staged','asr','tensor','causal','self','real-phase','finite-phase','branch','gbc','calculus','efsc','shuffle','csp','architecture']
fns=[primary]+[DB[k]['file'] for k in order if DB[k]['file']!=primary]+prio
sections={primary:'Determination Under Evolution  /  Edition 20',prio[0]:'Priority report  /  Three-adic composition',prio[1]:'Priority report  /  The price of a future observation'}
offsets={};starts=N
for f in fns:
 offsets[f]=starts
 with fitz.open(f) as doc:starts+=len(doc)
for k in order:
 r=DB[k];f=r['file']
 if f!=primary: sections[f]=r['title']
 a,b=r['range'] or [1,len(fitz.open(f))]
 r['start']=offsets[f]+a;r['end']=offsets[f]+b;r['entry']=order.index(k)+1
assert starts==779 and len(set(r['record'] for r in rr))==17
with open('tables/register.csv','w',newline='') as fr:
 wri=csv.writer(fr)
 wri.writerow(['entry','author','Zenodo_date','kind','record','title','link','manuscript','reader_from','reader_to','source_sha256','match'])
 for k in order:
  r=DB[k]
  wri.writerow([r['entry'],'Devin J. Wright',r['date'],r['kind'],r['record'],r['title'],r['url'],r['file'],r['start'],r['end'],hashlib.sha256(Path(r['file']).read_bytes()).hexdigest(),'by title and subject, no byte comparison to deposit'])
print('pages',starts)
short=out/'NIGHTFALL_What_a_Record_Preserves_21.pdf';big=out/'NIGHTFALL_Integrated_Reader_21.pdf'
web='https://zenodo.org/communities/nightfall-research/records?q=&l=list&p=1&s=20&sort=newest'
git='https://github.com/d3lefts/d3lefts/blob/main/'
repo=git+'research/nightfall/FLAGSHIP_UNIFICATION_20261223.md'
for k,f in [('l','lora/Lora_400Regular'),('i','lora/Lora_400Regular_Italic'),('b','dm-sans/DMSans_700Bold'),('s','dm-sans/DMSans_400Regular'),('m','dm-mono/DMMono_400Regular'),('d','DejaVuSans')]:
 met.registerFont(TTFont(k,'fonts/'+f+'.ttf'))
w,h=A4;L=45;R=w-L;W=R-L
c=Canvas('raw.pdf',pagesize=A4,invariant=1,pageCompression=1)
title='What a Record Preserves'
c.setTitle('NIGHTFALL   /   '+title+'   /   Synthesis 21.1')
c.setAuthor('NIGHTFALL Research  /  AI-assisted working synthesis of work by Devin J. Wright')
ink='#0A2636';navy='#072333';teal='#056A68';verd='#137975';gray='#475E6A';pale='#EAF3F1';rust='#A9401A';orange='#FFAB72';blue='#37556A';linec='#B6CFCE';mint='#91E1D0';cream='#FFF9EC';white='#FFFFFF'
def fill(color):c.setFillColor(HexColor(color))
def box(x,y,a,b,color):
 fill(color);c.rect(x,h-y-b,a,b,stroke=0,fill=1)
def line(x,y,u,v,color=linec,t=.6):
 c.setStrokeColor(HexColor(color));c.setLineWidth(t);c.line(x,h-y,u,h-v)
def dot(x,y,r,color):
 fill(color);c.circle(x,h-y,r,fill=1,stroke=0)
def runs(s,k):
 for ok,ss in groupby(s,lambda x:ord(x) in met.getFont(k).face.charToGlyph):
  t=''.join(ss);a=k if ok else 'd'
  assert all(ord(g) in met.getFont(a).face.charToGlyph for g in t),(k,t)
  yield t,a
def wid(s,k,f):return sum(met.stringWidth(t,a,f) for t,a in runs(str(s),k))
def txt(x,y,s,k='s',f=11,col=ink,align='l',limit=0):
 s=str(s)
 sw=wid(s,k,f)
 if limit and sw>limit:
  f*=limit/sw;sw=limit
 if align=='c':x-=sw/2
 if align=='r':x-=sw
 fill(col)
 assert x>=0 and x+sw<=w+.1,(p,x,y,sw,s)
 for t,a in runs(s,k):
  c.setFont(a,f);c.drawString(x,h-y,t);x+=met.stringWidth(t,a,f)
 return sw
def wrap(s,k,f,width):
 ret=[];t=''
 for u in s.split():
  if wid((t+' '+u).strip(),k,f)>width and t:ret.append(t);t=u
  else:t=(t+' '+u).strip()
 if t:ret.append(t)
 return ret
def block(x,y,s,width,k='s',f=11.65,lh=16.15,col=ink):
 for st in wrap(s,k,f,width):
  txt(x,y,st,k,f,col);y+=lh
 return y
def eqpath(x,y,t,size=17,color=ink,lim=W-20):
 a=TextPath((0,0),'$'+t+'$',size=size,prop=FontProperties(family="DejaVu Sans"),usetex=False)
 b=a.get_extents();fac=min(1,lim/b.width)
 c.saveState();c.translate(x-fac*(b.xmin+b.xmax)/2,h-y-fac*(b.ymin+b.ymax)/2);c.scale(fac,fac);fill(color)
 r=c.beginPath();last=None
 for pts,cmd in a.iter_segments(curves=True,simplify=False):
  if cmd==MP.MOVETO:r.moveTo(*pts)
  elif cmd==MP.LINETO:r.lineTo(*pts)
  elif cmd==MP.CURVE3:
   x0,y0=last;u,v,g,j=pts
   r.curveTo((x0+2*u)/3,(y0+2*v)/3,(g+2*u)/3,(j+2*v)/3,g,j)
  elif cmd==MP.CURVE4:r.curveTo(*pts)
  elif cmd==MP.CLOSEPOLY:r.close()
  if len(pts)>=2:last=pts[-2:]
 c.drawPath(r,fill=1,stroke=0,fillMode=1);c.restoreState()
 return b.height*fac
links=[];toc=[];heights=[]
def link(x,y,u,v,target):
 if isinstance(target,str):c.linkURL(target,(x,h-v,u,h-y),relative=0,thickness=0)
 else:links.append((p,(x,y,u,v),target))
def tag(x,y,s,t,al='l',color=teal,siz=9):
 a=txt(x,y,s,'m',siz,color,al)
 if al=='r':x-=a
 line(x,y+2.6,x+a,y+2.6,color,.45);link(x-1,y-10,x+a+1,y+4,t)
p=0
def head(group,t,lead):
 global p,y
 p+=1;toc.append([2,t,p])
 txt(L,35,'N I G H T F A L L     /     2 1','b',9.6,teal)
 txt(R,35,group.upper(),'m',8.8,gray,'r')
 line(L,48,R,48);txt(L,92,t,'l',29,ink,limit=W)
 y=block(L,122,lead,W,'s',13.1,18.2,teal)+15
def par(s,gap=9,f=11.65):
 global y
 y=block(L,y,s,W,'s',f,f*1.385)+gap
def sub(t):
 global y
 y+=5;txt(L,y,t,'b',14.3,ink,limit=W);y+=21
def eq(s,sz=18,ht=49):
 global y
 box(L,y-7,W,ht,pale)
 a=eqpath(w/2,y-7+ht/2,s,sz,teal,W-28)
 assert a<=ht-5,(p,'eq',a)
 y+=ht+13
def card(s,t,sz=11.3):
 global y
 lines=wrap(t,'s',sz,W-29);ht=37+len(lines)*sz*1.35
 box(L,y-8,W,ht,pale);box(L,y-8,3,ht,teal)
 txt(L+14,y+10,s.upper(),'m',9.4,teal)
 block(L+14,y+29,t,W-29,'s',sz,sz*1.35,ink)
 y+=ht+11
def table(rows,widths,lh=24,sz=10.8):
 global y
 assert abs(sum(widths)-1)<.001
 for i,r in enumerate(rows):
  box(L,y-10,W,lh,ink if i==0 else pale if i%2 else '#F6F8F7');x=L
  for v,q in zip(r,widths):
   txt(x+10,y-10+lh*.5+3.5,v,'b' if not i else 's',sz,white if i==0 else ink,limit=W*q-16)
   x+=W*q
  y+=lh
 y+=14
def done(note=''):
 global y
 heights.append(round(y))
 if y>788:print('TIGHT',p,y)
 if note:txt(L,781,note,'s',9.3,gray,limit=W)
 line(L,794,R,794)
 tag(L,813,'NIGHTFALL   /   CONTENTS',26 if p!=26 else 2,siz=8.4)
 txt(w/2,813,'Working synthesis    /    27 December 2026','s',9.1,gray,'c')
 txt(R,813,f'{p:02}    /    26','m',9,teal,'r')
 c.showPage()
def square(x,y,n,cells,col=teal,bg='#DCE9E9',g=2):
 for i in range(9):
  a,b=divmod(i,3);q=(n-2*g)/3
  box(x+b*(q+g),y+a*(q+g),q,q,col if i in cells else bg)
def edition(n):return N+n
# Cover. Nine demands by omitted row and column
p=1;toc.append([1,'21    /    What a Record Preserves',1])
box(0,0,w,h,navy);line(L,62,R,62,'#416476')
txt(L,45,'N I G H T F A L L','b',14,mint);txt(R,45,'RESEARCH     /     SYNTHESIS 21.1','m',10,cream,'r')
txt(L-2,161,'What a Record','l',58,cream);txt(L-2,225,'Preserves','l',58,cream)
txt(L,271,'One test for recovery, prediction and price','i',17.6,mint,limit=W)
for i in range(3):
 for j in range(3):
  X=L+66*j;Y=342+66*i
  square(X,Y,55,{a for a in range(9) if a//3!=i and a%3!=j},mint,'#214154',2)
for j in range(3):
 x=L+279;y=343+66*j
 line(L+194,y+26,L+239,y+26,'#66898E',.9);dot(L+239,y+26,2.5,orange)
 square(x,y,55,{a for a in range(9) if a//3!=j},orange,'#214154',2)
 txt(x+75,y+31,'OMIT ROW   '+str(j+1),'m',9.1,cream)
txt(L,568,'09   /   RECTANGLES','m',9,mint);txt(L+279,568,'03   /   PURCHASED REGIONS','m',9,orange)
line(L,610,R,610,'#416476')
txt(L,646,'Seventeen Zenodo records read together with','l',18.2,cream)
txt(L,671,'Determination Under Evolution and two priority studies.','l',18.2,cream,limit=W)
txt(L,723,'Devin J. Wright    /    NIGHTFALL Research','b',13,mint)
txt(L,746,'AI-assisted working synthesis     ·     27 December 2026','s',10.8,cream)
tag(L,793,'READING GUIDE     /     02',2,color=mint);tag(R,793,'PUBLIC RECORDS     /     17',web,'r',orange)
c.showPage()

head('I    /    Reading guide','One record, different questions','A buyer can afford three reports from a menu of 478. If the buyer must answer a different question tomorrow, which three should they buy today?')
par('On nine qubits the three regions on the cover answer today’s question at its optimal worst-case error. All three omit a different row. If a particular two-qubit operation might occur tomorrow, this bare design fails. Add one site from its missing row to each region and the price stays at three. The number of optimal designs falls from 128 to 54.')
par('The acceptable error, the menu of inputs and the price per report have stayed fixed. Only the future changed. This is why the older work on generating a source, estimating one number and preserving a decision belongs in the same volume.')
sub('How the papers fit together')
table([['Question','Decisive distinction','Start here'],['Can we simulate a query?','Generating a law versus estimating a score','05–06'],['Can we recover a state?','A continuous policy versus arbitrary branching','07'],['What certifies an answer?','Having a witness versus finding one','08, 11'],['What survives evolution?','An agreed history versus a positive state','09–10'],['What composes exactly?','Surviving answers and their minimum price','11–22']],[.309,.536,.155],27)
sub('What changes in this synthesis')
par('Fix the reports to find the answers they preserve. Fix the answers to find the cheapest reports. Both are sections of one relation. On pages 19–22 a single observable family connects exact recovery to the original prediction problem. For two or more grids, the minimum first reaches three reports at weight 2/7. Under the all-combinations restriction it stays exponential.')
card('Reader convention','The integrated volume contains the earlier 484-page reader, 13 additional manuscript copies and two priority reports. Four of the 17 works already occur in the earlier reader. Pages 5–8 link every public record and identify the corresponding pages in the integrated volume.')
done('The new arguments on pages 11–22 are working results. They have no separate claim of priority or external review.')
head('I    /    Assessment','Which results stand out?','The clearest change after restoring the earlier papers is the place of the edit-ideal calculus. It supplies the most reusable mathematical result in the deposited collection.')
rank=[
 ('The sharp-time obstruction','Study 09','The strongest conceptual claim. Even one wave generator and the specified spatial actions conflict with a positive state on every word in dimension two or above. The proof extracts regularity from the hypotheses. The controls make the boundary unusually informative.'),
 ('The Calculus of Structure','Record 13','The strongest deposited structure theorem. The product law keeps the entire sequence of obstruction ideals, including information that the first distance threshold discards. It gives a direct route to the question on page 11.'),
 ('The price of a future observation','Edition 20','The most concrete finite result. The option to intervene has two exact optimum curves. Their difference vanishes for eleven consecutive budgets and then returns. Both a lower bound against every decoder and matching purchases matter.'),
 ('Correlated simulation and tensor characters','Records 01–07','The widest algorithmic reach. In the same source family, representing the dependence can cost exponentially more than estimating a bounded scalar. The primitive-support projection identifies how to avoid paying that bill.'),
 ('Faithful formal quantization','Study 10','The technically distinctive step is preserving the relations among actual local functions on a restricted field domain. This is a more precise contribution than the use of the enveloping algebra itself.'),
 ('Geometry, coherence and branching','Records 09–12','The cleanest changes of regime. Pairwise data hide a geometry visible at order three. Coherence and mixed-state determination have larger, different thresholds. Continuity of a policy changes what adaptivity can buy.'),
 ('Effective arithmetic classification','Record 14','A strong independent result. A finite torsion catalogue controls all sufficiently high powers. The arithmetic input is substantial and explicit. This work also brings the previously omitted record into the synthesis.')]
for i,(t,a,b) in enumerate(rank):
 txt(L,y+2,f'{i+1:02}','m',12,rust);txt(L+33,y+2,t,'b',13.4,limit=W-153)
 txt(R,y+2,a.upper(),'m',8.5,teal,'r')
 y=block(L+33,y+19,b,W-33,'s',11.15,14.55)+16
done('Editorial judgment by scope, strength of comparison and reuse. The prospectus and this draft’s new results are unranked.')
head('I    /    Common principle','One test in two directions','A record preserves a question if every pair of inputs requiring different answers leaves distinguishable evidence. Recovery and price are obtained by fixing opposite sides of this relation.')
sub('A rule for exact reports and adversarial damage')
par('Choose a finite menu U. An input x supplies one exact value per label. A report can itself be a vector or a density matrix. The buyer learns a request a after the purchase and must estimate a bounded real score Fₐ(x) with absolute error at most b. At most s labels are erased and at most t further values are replaced.')
eq(r'q=1+s+2t,\qquad d_U(x,y)=\#\{i\in U:D_i(x)\ne D_i(y)\}.',16,43)
par('A decoder exists exactly when every pair with a score gap greater than 2b for some allowed request differs in at least q reports. To prove necessity, erase up to s differing entries and split the remaining disagreements into two groups of size at most t. A common received word then forces the same answer for the two inputs.')
par('For sufficiency, take the midpoint of the interval of compatible scalar scores for the announced request. Its width is at most 2b. Thus the recoverable questions are exactly those with risk at most b. Taking the least cost of any such menu gives the inverse price.')
eq(r'r_q(U,F)=\frac{1}{2}\sup_{d_U(x,y)<q}|F(x)-F(y)|,\qquad C_q(F,b)=\min_{r_q(U,F)\leq b}c(U).',16.5,47)
sub('Five views of the same decision')
table([['Object','What it measures'],['Indistinguishability','Which pairs give exactly the same undamaged record?'],['Linear span','Which scores are already direct combinations of the readings?'],['Algebra','What can successive allowed operations generate?'],['Resources','How many calls, labels, coordinates or bits does a policy use?'],['Edit ideals','Which polynomial certificates survive specified changes?']],[.29,.71],25,10.7)
par('For a family of requests take the supremum of their risks before minimizing cost. Page 18 explains why merging compatible inputs can lose accuracy.')
done('Source connections   /   December 23 unification note, parts A–F   ·   Edition 20, Proposition A')
# Each register item links directly to Zenodo and to the copy in the long volume.
def record(key,t,s,small=False):
 global y
 r=DB[key];n=r['entry'];st=r['start'];end=r['end']
 line(L,y-5,R,y-5)
 txt(L,y+17,f'{n:02}','m',11,rust)
 txt(L+32,y+17,t,'b',13.7 if small else 14.2,ink,limit=W-34)
 top=y+35
 tag(L+32,top,'ZENODO   '+str(r['record']),r['url'],siz=8.6)
 txt(L+173,top,r['date']+'    /    '+r['kind'].upper(),'m',8.5,gray)
 tag(R,top,f'READER   {st}–{end}',st,'r',siz=8.6)
 y=block(L+32,y+55,s,W-32,'s',11.05 if small else 11.65,14.25 if small else 15.9)+ (7 if small else 14)
def shelf(s):
 global y
 if y<696:card('Connection',s,11.05)
 else:par(s,0,10.4)
 done()
head('II    /    Public register     1 of 4','The price of simulating a number','The first four papers ask how many original input coordinates a classical observer must read. The simulated quantity is a scalar. The answers depend on how dependence is represented.')
record('wyner','Dimension-free simulation under correlated inputs','At fixed degree and accuracy, a deterministic simulation of a bounded low-degree function costs at most a constant times one plus Wyner common information, with the law allowed to correlate finite coordinates. The constant carries the accuracy and degree dependence. This is an upper bound on queries.')
record('quadratic','Quadratic influence beyond the Boolean cube','For bounded functions of Hoeffding degree at most two on product spaces, variance squared is bounded by the largest coordinate influence times the squared uniform bound and a constant below 105.42. The exponent is sharp. The coordinates may have different laws, including very small atom probabilities.')
record('fiber','Beyond common information','For two quantum sign queries, count how many independent combinations of labels give the same character. On fixed-local-dimension pure binary tensors of depth L, a deterministic nonadaptive estimator uses O(L³) original labels at fixed accuracy and failure probability. This changes the accounting on sources with large common information.')
record('staged','Staged Wyner simulation','For globally bounded [0,1] quadratics the sufficient budget becomes O(1/τ + Cᵂ/τ³) at mean-square error τ, where Cᵂ denotes Wyner common information. On the depth-L binary tensor source, even optimizing the stated exact local representations leaves those representation-based budgets exponential.')
shelf('A large bill for one sufficient construction gives no lower bound on all ways of estimating the score. The same tensor family supplies both sides of that distinction.')
head('II    /    Public register     2 of 4','Where dependence costs money','A local parity check, a repeated observation and a persistent memory each use the same source differently. These four results identify which expense each use incurs.')
record('asr','Localized structural information','For binary coset mixtures, charge local constraints by increments of dual rank. A unique least deletion set enforces the required residual rank-density bound. Generalized Hamming weights determine its size. The general query bound uses an influence hypothesis. The quadratic analysis gives additional explicit regimes.')
record('tensor','Nonadaptive simulation of tensor characters','A polynomial in a nullity operator removes dependent supports while preserving a restricted function. For fixed degree d and local dimension, the largest independent-support frequency multiplicity has sharp exponent d − 1 in depth L. The estimator needs O(Lᵈ⁻¹/(ε²δ)) labels. The same exponent need not be a query lower bound.')
record('causal','Causal observation under correlated inputs','For guarded scores chosen as a history unfolds, the deterministic causal policy pays the sum of the stage costs in expected original-coordinate queries. Its shared-information term is charged at the largest squared residual oscillation divided by that stage’s error tolerance. This gives a way to bound closed-loop tracking error.')
record('self','Global self-projection','Under the finite-field linear network assumptions and uniform initialization, distributed homogeneous memory equals central predictive memory plus conditional Wyner common information and a further cost for preserving internal dynamics. A restricted three-bit realization can conceal a much larger plant until interventions change what can be seen.')
shelf('The shared term in a query bound and the extra term in an exact memory identity have different units. The latter theorem interprets “simulation” as reproducing specified controller records.')
head('II    /    Public register     3 of 4','When the same data hide more','A measurement policy can branch on what it has seen. A memory can hide information in its phases. The two possibilities affect opposite sides of retrieval.')
record('real-phase','Real phase retrieval','In dimension n ≥ 2, squared-linear readings require n + 1 steps under arbitrary adaptivity. Continuous choices of oriented measuring vectors on attainable histories and fixed frames require 2n − 1. With 2n − 2 readings on the specified annulus, the optimal continuous error is half the radial width.')
record('finite-phase','Finite-field phase retrieval','Over a finite field, for a powering exponent dividing the multiplicative group order, the optimal adaptive depth in dimension k is k plus the cost of k − 1 residual phases under powered affine queries. Over the nine-element field, nine signs pack optimally into four readings. The paper obtains exact square-query counts through dimension sixteen.')
record('branch','Branch to Find, Magic to Hide','With continuous scalar readings on a compact metric space, continuous selection matches a fixed questionnaire at every error level. Arbitrary branching needs the covering dimension or one more for exact recovery. For the glued [22m, 6m + 1, 5] codes, worst stabilizer and unrestricted equal-amplitude phase orders are 9m and 10m.')
record('gbc','Geometry Before Coherence','For L ≥ 2 tensor copies of the binary [3,2,2] code, pairs are uniform. Triples recover the labeled geometry. The sharp determination order for coherent equal-amplitude states is 2ᴸ. For states positive definite on the code it is 2 · 3ᴸ⁻¹, including after any positive strength of the specified independent dephasing.')
shelf('At depth two these thresholds are 3, 4 and 6 on the same nine sites. Page 13 identifies a separate threshold for a restricted family of character phases and explains when the numbers coincide.')
head('II    /    Public register     4 of 4','Certificates and physical probes','Some obstructions admit a finite list. Others require a sequence of ideals or a calibrated family of measurements. The certificate specifies exactly which claim it supports.')
record('calculus','The Calculus of Structure','For blockwise polynomial encodings the obstruction ideal at level r of a product is the sum of products of factor ideals at levels adding to r. The law holds over every field. Retaining the whole sequence makes it possible to ask when saturation at one level extends to the next.',True)
record('efsc','Effective finite structural classification','For a finite polynomial system over a number field, a computable uniform threshold reduces high powers on each support to finitely many rational torsion cosets. For maps, either no positive exponent gives injectivity or every sufficiently large exponent coprime to the roots-of-unity count works. The proof imports a power-sum estimate.',True)
record('shuffle','Four- and five-shuffles in permutations','The exact lengths forcing a consecutive shuffle factor are 20 for four and 31 for five. Comparison posets give the finite upper-bound test. Avoiding permutations one step shorter supply the lower bounds. The two certificates have different jobs.',True)
record('csp','Causal spectral projection','In the calibrated correspondence regime, twenty smooth angular probes in three timelike frames recover the Riemann tensor from fourth-order corner data. Both counts are minimal in that linear interface. Nine affine null coefficients recover the trace-free Ricci part. Dynamics requires further physical hypotheses.',True)
record('architecture','An Architecture of Knowing','The frozen doctoral prospectus organizes the original research questions about observation, representation and adaptive decision-making. It gives the historical motivation for keeping these costs separate. It contributes no extra theorem to the ranking.',True)
done()

head('III    /    The flagship     1 of 2','Clocks, observables and states','Three different tests ask whether length records agree, whether an algebra exists, and whether a positive state can live on that algebra at a fixed physical value of Planck’s constant.')
sub('An order defect measured in lengths')
par('In Study 10, advance two clock profiles n and m in opposite orders, then apply the same tilt to both records. The mixed variation of squared length probes an unknown local bracket. In the measured spatial covector the nuisance term is parallel to the momentum j. Project away that line. For a first-order bracket the remaining signal is')
eq(r'P_j\left(a[m]\,Dn-a[n]\,Dm\right),\qquad a=H_y A,\qquad \{H(n),H(m)\}=\int nA[m].',16,45)
par('Two profile pairs suffice after calibrating the line. Three fixed pairs suffice without advance calibration. These are optimal counts in this response model, with s + 2t extra pairs for damage. The probe differs from measuring a Riemann tensor in a given smooth geometry, as in record 16.')
sub('What the dynamical conclusion requires')
par('The weight-one ansatz H(e,y,s), momentum covariance and regularity are inputs. The Lorentzian branch, independent matter variations and the metric rigidity hypotheses support the Einstein conclusion. Formal comparisons use Taylor coefficients. Actual agreement requires existing smooth transport along the relevant homotopies. A causal reference fluid supplies local spacelike graphs on a strict positive-density branch.')
sub('Two different quantization tests')
par('Study 10, Theorem 15.1 and Lemma 15.4, identify the actual multiplication relations on open field domains using quotients by local functions flat at each record. This lets the formal PBW product descend. Its commutator with one local generator preserves the Poisson action. Positivity in ordered power series uses a leading coefficient.')
par('Study 09 asks for a normalized positive functional finite on every word at real nonzero ℏ. For the scalar canonical pair, one sharp-time wave action, localized translations and one volume-preserving stretch exclude it in spatial dimension at least two. Translation actions and positivity force local regularity. Iterated commutators then require orders incompatible with a uniform Baire bound.')
done('Each free action separately has a positive realization. The massless circle admits both. See Edition 20, pp. 31–36.')
head('III    /    The flagship     2 of 2','The price of keeping an option','Each purchased label supplies an exact reduced density matrix. The buyer learns later whether to predict the original score or its value after a specified operation.')
par('Let R run over the nine two-by-two rectangles of the square. Let B run over the six complements of permutation matrices. Write X for the Pauli product on the indicated sites. No eligible region may contain a B. The original score is the expectation of T. The estimator uses L.')
eq(r'T=\frac{1}{6}\sum_B X_B,\qquad L=\frac{1}{18}\left(I+\sum_R X_R\right),\qquad \Vert T-L\Vert_{\rm op}=\frac{4}{9}.',17.8,56)
par('Edition 20 proves the optimum error 4/9 for arbitrary inputs. At q = 1 + s + 2t, the extra purchase price below allows either no call or one ordered call of the pair instrument, with known phase and outcome forgotten. Both total prices increase. Their difference disappears and returns.')
def premium():
 global y
 y+=2;yc=y+96
 area=W/22
 for n in [0,9,18,27]:
  line(L,yc-3.2*n,R,yc-3.2*n,'#CEDFDE',.55)
 for j in range(1,23):
  x=L+(j-.5)*area;a={7:4,8:6,9:2,21:18,22:27}.get(j,0)
  if a:box(x-7,yc-3.2*a,14,3.2*a,rust);txt(x,yc-3.2*a-5,a,'b',10.1,rust,'c')
  else:dot(x,yc-1.4,1.7,teal)
  txt(x,yc+14,j,'m',8.8,gray,'c')
 txt(L,y+8,'EXTRA REPORTS','m',8.6,teal)
 txt(L+area*14.5,yc-16,'11 consecutive zero premiums','s',10.4,teal,'c')
 txt(R,yc+31,'Reliability demand  q','s',9.8,gray,'r')
 y=yc+51
premium()
par('The two prices are 24 and 30 at demand 8, then 42 and 42 at demand 10. By demand 22 they are 150 and 177. No menu works above 22. The costs count distinct marginals. Physical tomography would need an additional model for copies and finite precision.')
sub('Why the program matters')
par('For exact Pauli-X scores on the original wires, the maximum number of extra sites to cover after d ≥ 1 calls is d for fixed words, 2d − 1 for adaptive final scores and 2d for joint events and scores, capped by the remaining sites. With arbitrary channels the prediction risk is half the output spectral width times the compatible trace-distance diameter.')
par('The same pair instrument on three unknown wires has sharp worst-case lengths 5, 7 and 10 for one clean wire, two clean wires and a guaranteed click. Its larger compiler uses extra memory and control. Three instructions are minimal in a separate fixed-word partition model with at least four labels and no spare register.')
done('Edition 20, pp. 8–18 and 22–26. The interpolating family on pages 19–22 includes this original static score.')
head('IV    /    New arguments     1 of 7','Which answers survive damage?','A code’s minimum distance tells us when every coordinate of the input can be recovered. The next question is which individual linear answers survive beyond that threshold.')
par('Let A have m report blocks on a finite-dimensional vector space V over any field. Block i returns the evaluations of a basis of a subspace Lᵢ of the dual. Count a damaged block once. Let w(x) count the blocks that do not vanish on x. All of V is allowed as input. The exact recoverable scalar space at demand q ≥ 1 is')
eq(r'W_q(A\otimes B)=\sum_{ij\geq q}W_i(A)\otimes W_j(B).',20,62)
par('Indeed, a difference with fewer than q nonzero reports can be hidden by the erasures and substitutions of page 4. Exact answers therefore annihilate every such difference. Conversely, every pair compatible with one word then has the same answer. For each deleted set D, the annihilator of the remaining row span consists precisely of differences supported on D. Duality gives the intersection.')
sub('Proposition 1     /     A certificate inside the point ideal')
par('In the polynomial ring Sym(V*) let (Lᵢ) be the ideal generated by the linear forms in report i. For 1 ≤ q ≤ m define the block product ideal below. Then')
eq(r'I_q=\sum_{|S|=q}\prod_{i\in S}(L_i),\qquad W_q(A)=\{f\in V^*: f^q\in I_q\}.',18,54)
par('Proof. Take any q elements of W, possibly different. Expand the first in the sum of report spaces. In each term expand the second using all spaces except the index just used. At step j, the j − 1 used indices form an allowed deletion. Every resulting term belongs to the ideal. In particular the qth power of each f belongs. Conversely, every generator vanishes on x of weight below q, so membership forces f(x) = 0 there. This proof also works over finite fields.')
par('For comparison to point edits over an infinite field, the edited origin is the union of coordinate subspaces with fewer than q active blocks. Its ideal is generated by monomials touching q distinct blocks. Pulling these generators back gives the displayed ideal. Over finite fields the formal ideal is the definition here.')
done('This identifies the linear part of the radical for point products. General subspace edit ideals can retain more information.')
head('IV    /    New arguments     2 of 7','The full product rule','Give one buyer all pairs of reports. A pair measures the entire tensor product of its two row spaces. The unknown input can be any tensor, including a sum of many simple tensors.')
sub('Proposition 2     /     The surviving linear space')
par('Let A and B have m and n blocks on V and U. Write their block spaces as Lᵣ and Mₛ. The paired system has one block Lᵣ ⊗ Mₛ for each (r,s). Its filtration is')
eq(r'W_q(A\otimes B)=\sum_{ij\geq q}W_i(A)\otimes W_j(B).',20,62)
par('The sum uses 1 ≤ i ≤ m and 1 ≤ j ≤ n. For an empty sum take zero. In particular, one gets the entire hierarchy of answer spaces, including mixed linear combinations.')
sub('Proof     /     Count rows before columns')
par('Take f in the level-i space and g in the level-j space. If f ⊗ g detects z, contracting z against g gives a vector detected by f. At least i row blocks see this vector. In each such row r choose a form in Lᵣ with nonzero value. Contracting z against that form gives a vector detected by g. At least j column blocks see it. Thus z has at least ij active pairs. The same lower bound q holds for any sum of qualifying products that detects z, since some term detects z.')
sub('Proof     /     Expand the missing directions')
par('For the reverse inclusion, filter V by the spans of inputs of weight at most i. Extend a basis at each successive level using actual inputs of that weight, including weight zero. Do this also for U. The dual vector of a positive-level i basis element annihilates all lower levels and belongs to Wᵢ.')
par('Each product of two primal basis vectors has weight exactly the product of its levels. A functional in the left side must vanish on every such product with ij below q. In the dual product basis only the terms on the right remain. This proves equality without any hypothesis on the rank of the unknown tensor.')
card('Two operations, two arithmetic rules','The Calculus adds edit levels for side-by-side data. Paired reports multiply the visible row and column counts. Applying the additive law to the paired experiment would price a different observation.')
done()
head('IV    /    New arguments     3 of 7','One space has two meanings','For a binary linear code, an answer protected against damage is precisely a phase difference that small quantum marginals cannot reveal. Increasing the damage budget shrinks both spaces.')
par('Use the code C itself as input space and read each bit separately. Let f and g be binary linear forms on C. Encode them by signs in the equal-amplitude states below. A k-site record means the complete collection of marginals on at most k sites.')
eq(r'|\psi_f\rangle=|C|^{-1/2}\sum_{x\in C}(-1)^{f(x)}|x\rangle.',19,52)
sub('Corollary 3     /     Protected answers and invisible phases')
par('The two states have the same k-site record if and only if f − g belongs to W at level k + 1. In classical terms, the bit (f − g)(x) can be recovered despite any k erased coordinates. Thus there are exactly two raised to the dimension of this space mutually orthogonal character states in each indistinguishable class.')
par('Proof. A matrix entry indexed by x,y can survive a partial trace onto S only if x − y is supported in S. Agreement of the forms on all words of weight at most k therefore suffices. Conversely, flipping the bits in the support of such a codeword v is a local operation. Its expectation is the sign (−1) raised to f(v). Equality of marginals forces all these signs to agree. Apply the characterization on page 11. Character orthogonality follows by pairing each word with a translate that flips a nontrivial sign.')
sub('What tensoring does to the whole spectrum')
par('Let aᵢ be the dimension gained when words of weight i join the span of shorter words. Define bⱼ similarly for a second code. Proposition 2 counts the invisible phase bits in their ordinary tensor product code exactly.')
eq(r'\dim W_{k+1}(C\otimes D)=\sum_{ij>k}a_i b_j.',18.5,53)
par('For the binary span of 100 and 011 the levels are 1 and 2. Its square has levels 1, 2, 2 and 4. Three phase bits remain hidden from single sites, one remains from pairs or triples, and none from four sites. Minimum distance alone would give only the first change.')
done('The character criterion is already in the December 23 note, part B. The filtration and spectrum formula connect it to certification.')

head('IV    /    New arguments     4 of 7','From survival to purchase','A fixed menu gives a distance test. To optimize the menu we need more. Here is a sufficient incidence structure that gives the entire price curve for every number of copies.')
sub('The purchase model')
par('There are N demands. Each report covers a specified subset. Buy distinct report labels of unit cost so each demand is hit at least q times. Assume all useful labels split into B disjoint classes. Within class a the covered sets partition the demands into cₐ equal pieces. Classes may partition the same demands differently. Sort the class sizes from smallest to largest.')
par('With k copies, a report label is a tuple and covers the Cartesian product of its sets. The demands are all ordered tuples. The buyer can choose any subset of tuple labels. Let P be the unrestricted price. For a tuple of class indices α let C(α) be the product of their sizes.')
eq(r'C(\alpha)=\prod_{\ell=1}^k c_{\alpha_\ell},\qquad P_k(q)=\sum_{\ell=1}^q C_{(\ell)},\qquad 1\leq q\leq B^k.',17.8,54)
sub('Proposition 4     /     Buy the cheapest whole classes')
par('The parenthesized costs are sorted with multiplicities. Each tuple of classes gives a bundle of C reports covering every demand exactly once. Distinct bundles share no labels. Buying the q smallest proves the upper bound.')
par('For the lower bound, every report in a bundle of size C covers exactly Nᵏ/C demands. Hence sorting labels by decreasing hits lists entire bundles by increasing cost, with ties interchangeable. The first P labels in this order give q times Nᵏ hits. One fewer gives strictly fewer, even before checking where the hits land. No cheaper design works. Each demand occurs exactly Bᵏ times, so greater demands are impossible.')
sub('If all combinations must be bought')
par('Let p(r) be the sum of the r smallest one-copy costs. Buying all combinations from k separate menus multiplies both their sizes and their minimum hit counts. The minimizing demand in each factor can be paired with all the others. Thus the exact restricted price is')
eq(r'D_k(q)=\min_{1\leq r_i\leq B,\ \prod_i r_i\geq q}\ \prod_{i=1}^k p(r_i).',16.4,54)
done('Both policies buy the same kind of joint reports. Only the allowed sets of labels differ.')
head('IV    /    New arguments     5 of 7','The square supplies the classes','Place k disjoint nine-qubit grids side by side. The input can be any single joint state on all 9k qubits. Buy exact joint marginals on tuples of eligible regions. Predict the expectation of the tensor power of L from page 10.')
sub('Why covering rectangle tuples is necessary and sufficient')
par('For each tuple of rectangles take the corresponding Pauli product P. It occurs in the tensor power with coefficient 18⁻ᵏ. The two input states below give identical marginals wherever even one required site is absent.')
eq(r'\rho_{\pm}=\frac{I\pm P}{2^{9k}},\qquad \operatorname{tr}(\rho_{\pm} L^{\otimes k})=18^{-k}\pm18^{-k}.',18,46)
par('A missing site traces out a traceless Pauli factor. The gap is twice the coefficient, so page 4 forces q hits for exact prediction, even for absolute error strictly below 18⁻ᵏ. Conversely q hits allow a strict majority after the damage, separately for each term. Any shorter term extends to a full tuple by adding rectangles in identity slots. This recovers the entire score, including on entangled inputs.')
sub('What the 478 labels cover')
par('Omitted sites must include an aligned pair. Of the 512 masks, exactly 1 + 9 + 18 + 6 omit a partial permutation instead. Two rectangles in an eligible region must share their row pair or their column pair. Otherwise their symmetric difference is forbidden. Their union is a strip containing a third rectangle.')
for a in range(3):
 square(L+a*59,y-3,46,{u for u in range(9) if u//3!=a},teal)
txt(L+193,y+12,'One class of three strips','b',12.2)
txt(L+193,y+31,'Each strip contains three of the nine rectangles.','s',10.8,gray)
y+=66
par('There are six bare strips. Each admits one of three extra sites, or none. The resulting 24 labels split into eight classes of three by orientation and extra-site position. For a fixed rectangle, of its 32 supersets, the omitted sites lie in a cross. Exactly 1 + 5 + 4 choices omit a partial permutation. Of 22 eligible supersets, eight are strip labels.')
par('This leaves 14 single-rectangle labels per rectangle. Group by taking one of each kind, giving 14 classes of nine. The other 328 labels hit no rectangle. Thus B = 22 and the costs are eight 3s and fourteen 9s.')
done('The input size here grows as 9k. Tensor powers of the binary code on page 13 instead multiply coordinate counts.')
head('IV    /    New arguments     6 of 7','Buying reports across two grids','The first savings come at demand 11, when the costs are 99 and 108. They disappear at 12. At demand 65 the buyer needs a more expensive kind of report for the first time.')
par('For k grids, a bundle using j of the nine-report classes has the following multiplicity and size. Buying in order of j gives the price up to demand 22ᵏ. At the endpoint, all 150ᵏ useful tuple labels must be bought.')
eq(r'b_j=\binom{k}{j}\,8^{k-j}14^j,\qquad c(j)=3^{k+j},\qquad p(r)=\max(3r,9r-48).',17,48)
table([['Two-grid demand','New bundles','Cost per bundle','Total at tier end'],['1 to 64','64','9','576'],['65 to 288','224','27','6,624'],['289 to 484','196','81','22,500']],[.29,.22,.24,.25],23)
prices=[{k:int(v) for k,v in r.items()} for r in csv.DictReader(open('tables/paired_prices.csv'))]
def chart():
 global y
 x=L+43;xx=R-8;top=y+20;bottom=y+144
 def px(q):return x+(xx-x)*(q-1)/483
 def py(v):return bottom-(bottom-top)*v/22500
 for v in [0,7500,15000,22500]:
  line(x,py(v),xx,py(v),'#C7DAD9',.6);txt(x-7,py(v)+3,f'{v:,}','m',8.1,gray,'r')
 for q in [1,65,160,288,380,484]:
  txt(px(q),bottom+14,q,'m',8.4,gray,'c')
 for key,color in [('cartesian_menu',rust),('free_menu',teal)]:
  for a,b in zip(prices,prices[1:]):
   line(px(a['q']),py(a[key]),px(b['q']),py(b[key]),color,1.25)
 for key,color in [('cartesian_menu',rust),('free_menu',teal)]:
  dot(px(287),py(prices[286][key]),3.0,color)
 for i,(label,col) in enumerate([('All combinations',rust),('Unrestricted',teal)]):
  Q=x+135*i;line(Q,y-2,Q+15,y-2,col,2.3);txt(Q+22,y+1,label,'b',10.4,col)
 txt(xx,y+1,'JOINT REPORTS','m',8.6,gray,'r')
 txt(xx,bottom+31,'Reliability demand  q','s',9.5,gray,'r')
 y=bottom+41
chart()
sub('65 hits per rectangle pair')
par('The joint design costs 576 + 27 = 603. A Cartesian purchase attains 792 with minimum hits 8 and 9, at costs 24 and 33. To check optimality assume r ≤ s. If r ≥ 9 the product costs at least 33². Otherwise try r = 3 through 8 with s the ceiling of 65/r. Smaller r cannot reach 65. The resulting minimum is 792.')
par('The largest two-grid ratio occurs at demand 287. Costs are 6,597 and 10,944, a ratio of 1216/733. For four grids at demand 30,976 the costs are 6,863,616 and 12,960,000. The single family on page 19 connects this price to the original observable.')
done('The source tables give all 484 two-grid demands, all tier endpoints and the largest ratios through twelve grids.')
head('IV    /    New arguments     7 of 7','When the penalty is exponential','For the equal-piece class systems of page 14, one condition decides whether requiring every combination can be exponentially wasteful. Two different class sizes suffice.')
par('Let Mₖ be the largest Dₖ(q)/Pₖ(q) over feasible q. Form the lower convex boundary F of the points (log r, log p(r)) for r from 1 to B. The slopes are at least one because p(r)/r is nondecreasing. If all sizes agree, the rate is one. Otherwise let a range over positive excesses of edge slopes above one.')
eq(r'H_a=\min_r\frac{p(r)}{r^{1+a}},\qquad Z_a=\sum_{\ell=1}^B c_\ell^{-1/a},\qquad R=\max\left(\{1\}\cup\{H_a Z_a^a\}_a\right).',16.6,52)
sub('Proposition 5     /     The kth root of Mₖ converges to R')
par('For x = (log q)/k, convexity bounds the Cartesian price below by exp(kF(x)). For the upper bound mix the two endpoints of the edge through x. Round the count of the larger endpoint up. This only increases the capacity and costs at most p(B)/p(1) times the lower bound. On an edge of slope 1 + a the exponential is Hₐᵏ q¹⁺ᵃ. At slope one it is p(1)ᵏ q, already bounded by the unrestricted price.')
par('For a positive excess a, apply Hölder to the q cheapest bundle costs C. Split each unit as C raised to 1/(1+a) times its reciprocal. The inverse-power sum over all tuples is Zₐᵏ. Thus')
eq(r'q^{1+a}\leq P_k(q)\,Z_a^{ak},\qquad M_k\leq \frac{p(B)}{p(1)}R^k.',17.7,45)
par('For the reverse bound, group tuples by the counts of each class index. There are at most (k + 1)ᴮ groups. Some group of b tuples, all of cost C, has b times C raised to −1/a at least Zₐᵏ/(k + 1)ᴮ. At demand b the unrestricted price is at most bC and the Cartesian price is at least Hₐᵏ b¹⁺ᵃ. Their ratio is at least (Hₐ Zₐᵃ)ᵏ divided by (k + 1) raised to Ba. Taking roots proves the limit.')
par('If exactly m < B classes have the smallest size c, the first edge leaving this run has excess a > 0 and Hₐ = c/mᵃ. Since Zₐ strictly exceeds m times c raised to −1/a, its rate exceeds one. If all sizes equal c, the unrestricted price is q cᵏ. Rounding a mixture of endpoints costs a factor at most B. With one class both prices agree.')
done('This is a worst-demand limit. At full demand both purchases cost exactly the same, for every number of copies.')
head('V    /    Boundary cases','The rate and its limits','The square has just two nonzero class sizes. Its rate simplifies enough to enclose with rational arithmetic. The result also shows why a positive tolerance needs a separate argument.')
sub('The asymptotic price of the purchase restriction')
par('Through r = 8 the one-grid price is 3r. Beyond it, log(9 exp(x) − 48) is strictly concave as a function of x = log r. The lower convex boundary therefore joins r = 1, 8 and 22. The edge beyond 8 gives the only positive slope excess and the following rate.')
eq(r'a=\frac{\log(150/24)}{\log(22/8)}-1,\qquad R=\left(1+\frac{14}{8}\,3^{-1/a}\right)^a.',19,51)
par('Grouping the tuples by the number of large classes gives just k + 1 groups. Rounding 8 and 22 costs a factor at most 150/24. For q below 8ᵏ, rounding 1 and 8 costs at most 8. Hence the finite and limiting claims are')
eq(r'\frac{R^k}{(k+1)^a}\leq M_k\leq 8R^k,\qquad 1.3534614229<R<1.3534614230.',17.4,46)
sub('What a joint report can reveal')
par('For full marginals each Pauli string appears in exactly the reports containing its support. A missing coefficient is witnessed by perturbing the maximally mixed state in the direction of that traceless Pauli string. At positive q no larger than the menu size, count the known identity as one dimension. For a full one-grid menu, demand 22 leaves 6,265 dimensions. At demands 484 and 485 the paired menu leaves 96,952,033 and 83,666,008, respectively. Many answers survive even when this particular L score fails.')
sub('Why the best approximate answer may depend on the survivor')
par('Take n independent sign coordinates with no prior on their values. Report i gives every bit except i. Allow all but one report to disappear. A surviving report determines the mean to error 1/n, sharply, by setting its missing sign to zero. Yet any single function computable exactly from every possible surviving report is invariant under each bit flip. It is constant and its best error for the mean is 1.')
par('This is why the exact filtration alone cannot price all approximate predictions. The result on page 15 extends only to the stated small-error window, which shrinks with k.')
done('Next we derive the original T product price from the same risk relation by matching three strips across all the grids.')

head('V    /    One family     1 of 4','One observation problem','The exact score on page 15 and the original static score on page 10 are endpoints of a single experiment. We can vary the requested observable without changing a site, a state or a report.')
sub('Normalize at the all-positive input')
par('Use k grids, each with the same nine-qubit observables T and L. Retain their full joint state, the menu of distinct joint marginals and the damage model of page 4. Normalize the product estimator to have largest value 5/9 for every k. For a known weight between zero and one, set')
eq(r'S_k=(9/5)^{k-1} L^{\otimes k},\qquad F_\lambda=(1-\lambda)S_k+\lambda T^{\otimes k}.',19,48)
par('For a fixed menu U let r(U,λ) be the best worst-case absolute error. The purchase price at tolerance b is the smallest size of a U with r(U,λ) ≤ b. This is one relation read in either direction. For the next theorem take the smallest attainable error with all reports.')
sub('Theorem 6     /     When do three reports suffice?')
par('With undamaged exact reports the full-menu error is 4λ/9. For every k ≥ 2, three joint reports attain that error exactly when λ ≥ 2/7. At λ = 0 the minimum is 3ᵏ. With a Cartesian purchase the minimum is 3ᵏ at every λ. For a single grid three reports suffice throughout.')
table([['Weight','Full-menu error','Least labels at that error, k ≥ 2'],['0','0','3ᵏ'],['0 < λ < 2/7','4λ/9','More than 3 and at most 3ᵏ'],['2/7 ≤ λ ≤ 1','4λ/9','3']],[.27,.254,.476],24)
par('The middle row states the exact three-report boundary. It does not assign a full price at every interior weight. Page 22 gives a subinterval where the price is exact. The original T task sits at λ = 1. At every number of grids its product score has error 4/9 with just three labels.')
card('The result in operational terms','The same three reports can be purchased before learning λ anywhere in [2/7, 1]. The decoder below is identical throughout that interval. Each report is larger as k grows. This counts labels, with no assertion of constant acquisition time or sample complexity.')
done('Working theorem, 27 December 2026   /   The normalization keeps the estimator scale fixed. The weight refers to this convention.')
head('V    /    One family     2 of 4','A decoder shared by every grid','A strip contains two whole rows or two whole columns. Choose a parallel triple on each grid. Match the strips in any order across the grids to make three joint reports.')
sub('The one-grid table')
par('Work in the joint X eigenbasis. A strip is active when some rectangle inside has sign −1. Its three signs multiply to one, so an active strip has exactly two negatives. The following are the only possibilities. They follow by enumerating the 512 sign patterns, or from the rank table of Study 00.')
table([['Type','Multiplicity','T','L','Active strips'],['A','32','1','5/9','0'],['B','288','−1/3','1/9','2'],['C','192','1/3','−1/9','3']],[.17,.245,.15,.16,.275],23.5)
par('With at most one grid outside A, S equals the corresponding one-grid L. With two or more outside A, the magnitudes of the T product and S are at most 1/9 and 1/45. Thus using S alone to estimate the whole family costs at most 4λ/9. All rectangle tuples suffice for S, so a Cartesian purchase of 3ᵏ labels attains this error.')
sub('Only three joint labels at the upper end')
par('For report j let mⱼ count how many of its k strips are active in a sign configuration. Take the expectation of the following score, one summand from each report. No cross-report sample matching is needed.')
eq(r'9G=5-2\sum_{j=1}^3 \mathbf{1}_{m_j>0}+\frac{2}{7}\sum_{j=1}^3 \mathbf{1}_{m_j=2}.',17.2,49)
par('For zero or one grid outside A, G equals S. For two, at λ = 2/7, the pairs of values (9G, 9F) are (11/7, 3/7) and (−5/7, 3/7) for two Bs with equal or unequal inactive labels, (−3/7, −3/7) for BC and (−1/7, 3/7) for CC. The largest difference is 8/7.')
par('With at least three grids outside A, either every label is active somewhere or exactly two labels are active in every non-A grid. Thus |9G| ≤ 1. At λ = 2/7, |9F| ≤ 2/21 + 1/35 < 1/7. At λ = 1, whenever at least two grids are outside A, |9G| ≤ 11/7 and |9F| ≤ 1. The required endpoint bounds follow. Affinity extends them to the entire interval.')
done('The scores are diagonal. Their pointwise bound holds in operator norm and hence for arbitrary entangled states.')
head('V    /    One family     3 of 4','Why fewer data fail','A lower bound must hold even for a nonlinear decoder. We construct two states with the same purchased reports. No decision rule can separate them.')
sub('The floor and the shape of a three-report purchase')
par('On one grid write D for the sum of the six forbidden Pauli products. For traceless Hermitian K use the two states (|K| ± K) divided by the trace of |K|. The other grids are all-positive X eigenstates. The half-gap of any score is its trace pairing with K divided by that same trace.')
par('For K = D every legal marginal agrees, and the half-gaps for S and the T product are 0 and 4/9. This proves the error floor. If a particular rectangle R has fewer than q hits on one grid, use K = D + Xᵣ, with Xᵣ the Pauli product on R. The half-gaps are 4/153 and 8/17, by direct sign summation. Their weighted average is 4λ/9 + 4/153. Page 4 defeats any such menu.')
par('Each grid must therefore cover every rectangle q times. At q = 1 at least three labels are needed per projection. Equality forces three parallel strips, each optionally enlarged by one site, by page 15. This also proves the Cartesian lower bound 3ᵏ.')
sub('A collision for every matching of three labels')
par('Use the first two grids. On each, transpose if necessary to make its strips horizontal. Draw an A configuration by setting cell signs to independent uniform row signs times independent uniform column signs. For Bᵢ, flip one uniformly chosen cell of the row omitted by label i. These have types A and B from page 20. Write BA, AB and BB equal for a uniform i, and BB different for a uniform ordered pair of distinct indices. Draw signs independently given the indices.')
eq(r'\rho_+=\frac{AA+2\,BB_{\rm different}}{3},\qquad \rho_-=\frac{BB_{\rm equal}+BA+AB}{3}.',17.3,48)
par('The notation denotes mixtures of eigenstates. For a given label the inactive law is the A strip law. The active law is independent of which retained row was flipped, since flipping both signs in the chosen column preserves the A law. An extra site is a fresh uniform sign due to the omitted row. On either mixture the two activity bits 00, 01, 10, 11 have probabilities (3, 2, 2, 2)/9. Thus the full three marginals agree. Append all-positive grids for k > 2.')
par('The scores differ by 16/135 for S and 16/27 for the T product. Hence the gap is 16(1 + 4λ)/135. This exceeds twice the permitted error, 8λ/9, exactly for λ < 2/7.',gap=1,f=11.4)
done('These witnesses are classical mixtures in the X basis. The upper bound covers all states on the same grids.')
head('V    /    One family     4 of 4','The price under damage','The threshold at 2/7 concerns the original three-label purchase with no damage. Above it, a matched triple can be repeated on disjoint labels. Its error guarantee survives a median vote.')
sub('Corollary 7     /     Exact price over a growing range')
eq(r'2/7\leq\lambda\leq1,\quad 1\leq q\leq 24^k/3\quad\Longrightarrow\quad \min_{r(U,\lambda)\leq4\lambda/9}|U|=3q.',17.4,48)
par('Each grid must supply 9q hits and each label supplies at most three. For equality every projected label must be a strip, possibly enlarged. This leaves at most 24ᵏ distinct tuples. The bound 3q therefore cannot continue past the stated range.')
par('For the construction take the eight disjoint strip triples per grid from page 15. For each of the 8ᵏ choices of one triple per grid, split its 3ᵏ tuple labels into 3ᵏ⁻¹ triples by adding the same offset modulo three to every label index. Each triple visits each grid’s three strips exactly once. This partitions all 24ᵏ tuples.')
par('Buy q disjoint triples. Discard those touched by erasures. At least 2t + 1 triples survive and at most t can contain replacements. The median of their decoded scores is within the required interval. At the other endpoint, λ = 0, the price is exactly Pₖ(q) of page 14. Both rules follow from the same report criterion.')
sub('What the same buyer pays for two grids at q = 65')
table([['Target and tolerance','Any subset','All combinations'],['S exactly','603','792'],['T product at 4/9','195','216']],[.48,.23,.29],24)
par('For the last entry, 9 and 24 labels from complete strip classes give 72 disjoint triples. Conversely a one-grid menu of size a has minimum hits at most u(a) = min(22, ⌊a/3⌋, ⌊(a + 48)/9⌋). Checking the 478 possible sizes per axis gives ab ≥ 216 whenever both b u(a) and a u(b) reach 65. The source supplies both lists and an exhaustive check.')
par('For λ < 1/(1 + 8 · 10ᵏ⁻¹), the price is also exactly Pₖ(q). The half-gap for any undercovered full tuple is (1 − λ)/(18 · 10ᵏ⁻¹) by page 15. This exceeds 4λ/9. With every tuple covered, the buyer recovers S exactly and uses the estimate on page 20.')
done('The same test covers announced channels. Use the family of output scores pulled back to the input, as on pages 4 and 10.')


head('VI    /    Transfers','Four costs on one code','On the same nine sites, the number of hidden phase bits, the price of a shared seed, the order of the smallest useful marginals and the number of reports can all be computed. They answer different questions.')
sub('A uniform binary code and its phase states')
par('Let A be the dimension spanned by words supported on at most k sites. Let P be the maximum, over partitions into blocks of size at most k, of the sum of dimensions of the subcodes supported in each block. Let r be the code dimension. Part B of the December 23 note gives the following two generation costs in bits.')
table([['Task','Price','At k = 4 on the square'],['Invisible character-phase bits','r − A','0'],['Initial common seed for sequential moves','r − A','0'],['Parallel conditional-independence cost','r − P','3']],[.53,.145,.325],25)
par('Moves affecting at most k sites connect exactly the cosets of the short-word span. With free fresh randomness a coset label suffices, and a deterministic start from a seed must specify this label. In parallel, conditional independence on a partition forces support inside a translate of the sum of the block subcodes. A uniform coset construction attains that bound.')
par('The [3,2,2] tensor square has dimension four. Its nine rectangles span it, and every two nonzero supports intersect. At size four this gives A = 4 and P = 1. On this same square, three carefully chosen marginal reports suffice for the approximate task on page 10. That price counts labels, while the table counts bits.')
sub('Three other transfers from the retained studies')
par('Recovering a qubit. Determining the encoded plus state from a collection of marginals differs from decoding an arbitrary unknown input in one region. Study 06 realizes every pair 5m + 1 ≤ K ≤ Q ≤ 6m + 1 on a fixed support of length 17m + 1 for m ≥ 2. Its separate 18-site example admits either ordering.')
par('Finding a certificate. In Study 02, ten private blocks of length four, no mandatory coordinates and tolerance one cost three equalities to certify an affirmative instance. The sharp accepting-path search cost is 21. Doubling the number of blocks leaves the certificate at three and raises search to 41.')
par('Recovering a current. For a linear marginal record M including normalization, an exact current map J is determined precisely when ker M lies in ker J. Opposing flows can still cancel. Even knowing the current leaves the symmetric part of the traffic undetermined.')
done('Reader guide   /   Edition 20, pp. 27–30   ·   Repository note, parts A–B   ·   Sections 11–13 of this synthesis')
head('VII    /    Evidence','What was checked','The tests below were run for this synthesis. They attack finite instances by different computations. They do not certify the analytic proofs or constitute independent peer review.')
sub('Finite checks included with this edition')
table([['Object','Separate calculation'],['One and two grids','478 labels, 22 partitions and 228,484 paired labels'],['All 484 paired demands','Sorted hit bound equals the actual constructed price'],['Cartesian restriction','Unpruned peak search for one through four grids'],['Binary block maps','105 product-ideal and 11,025 paired-space comparisons'],['All 66 nonzero length-four codes','330 phase tests and 4,356 tensor profiles'],['Matched strips','7,225,344 entries in 576 paired marginal tests for the 2/7 cut'],['Exponential rate','Rational log and exponential bounds enclose the base on p. 18']],[.369,.631],24,10.4)
par('The archive includes programs, price tables, purchase lists, logs and manuscript inputs. For Theorem 6 the tests enumerate all strip-activity patterns through six grids and compare the actual sign distributions of the two mixtures. The proof covers every k. Earlier Lean claims keep their original scope. This draft adds no Lean certificate.')
sub('How to read the priority evidence')
par('The two retained priority reports concern the instrument and the single-grid future-observation result. The following references give context for the new arguments. They establish that product ideals, weight hierarchies and Cartesian covering are existing subjects. No priority judgment is made for the extensions.')
for a,b,u in [
 ('Ş. O. Tohăneanu','On the De Boer–Pellikaan method for computing minimum distance','https://doi.org/10.1016/j.jsc.2010.06.021'),
 ('H. G. Schaathun and W. Willems','A lower bound on the weight hierarchies of product codes','https://doi.org/10.1016/S0166-218X(02)00449-3'),
 ('R. Ahlswede','On Set Coverings in Cartesian Product Spaces, pp. 926–937','https://www.math.uni-bielefeld.de/ahlswede/homepage/public/74.pdf')]:
 txt(L,y,a,'b',10.8,ink);tag(R,y,'SOURCE',u,'r',siz=8.4)
 txt(L,y+15,b,'s',10.8,gray);y+=39
par('The paired-space result concerns a span of low-weight directions. A generalized Hamming weight instead minimizes the union of supports over subcodes of prescribed dimension. The class-price argument also assumes equal-size partitions and distinct purchased labels.',gap=0,f=10.9)
done('The relevant question for a prior-art comparison is whether the hypotheses, quantity and sharp conclusion agree.')
head('VII    /    Concordance','Seventeen public records','Each title below opens its Zenodo record. In the integrated reader the page range opens the saved manuscript. These are matches by title and subject. Byte identity with deposited PDFs has not been established.')
shorts=['Dimension-free simulation under correlated inputs','Quadratic influence beyond the Boolean cube','Beyond common information','Staged Wyner simulation','Localized structural information','Nonadaptive tensor-character simulation','Causal observation under correlated inputs','Global self-projection','Real phase retrieval','Finite-field phase retrieval','Branch to Find, Magic to Hide','Geometry Before Coherence','The Calculus of Structure','Effective finite structural classification','Four- and five-shuffles','Causal spectral projection','An Architecture of Knowing']
versions=['v0.7 release','v0.7','v2.1','v1.4 certified','v4.3 publication','v4.0','v1','Saved copy','v7','Publication copy','Study 07','Study 08','Study 04','Study 03','v2.4','v7.0','Prospectus 0.7']
box(L,y-12,W,23,navy)
for a,x in [('ID',L+8),('PUBLIC RECORD    /    SHORT TITLE',L+36),('LOCAL COPY',L+319),('PAGES',L+433)]:txt(x,y+3,a,'m',8.6,cream)
y+=24
for j,k in enumerate(order):
 r=DB[k]
 if j%2==0:box(L,y-12,W,24,pale)
 txt(L+8,y+3,f'{j+1:02}','m',9.3,gray)
 txt(L+36,y+3,shorts[j],'b',10.3,teal,limit=277);link(L+33,y-10,L+314,y+9,r['url'])
 txt(L+319,y+3,versions[j],'s',10,gray,limit=107)
 tag(L+433,y+3,f"{r['start']}–{r['end']}",r['start'],siz=9.4)
 y+=24
y+=20
par('The December 2 repository roster contains 13 records. The live community adds the self-projection, arithmetic classification, calculus and branching works relative to that list. The December 23 note already discusses a larger roster and explicitly leaves the arithmetic paper outside its scope. This edition includes it.',f=11.5)
par('Sixteen entries are research preprints. The seventeenth is the doctoral prospectus. The dates on pages 5–8 are publication dates displayed by Zenodo. The register maps record identifiers to local file hashes.',f=11.5)
tag(L,y+1,'ZENODO COMMUNITY',web);tag(w/2-61,y+1,'DEC 02   /   ROSTER',git+'papers/flagship-corpus.json');tag(R,y+1,'DEC 23   /   NOTE',repo,'r')
done()
head('VII    /    Navigation','Read by question','In the 779-page reader the links open the retained studies. In the brief they return to related sections. Earlier works keep their own printed page numbers.')
def entry(id,title,a,b):
 global y
 if id in ['20','01','03','05','07','09','A','P1']:box(L,y-12,W,22.5,pale)
 txt(L+7,y+3,id,'m',9.4,gray)
 txt(L+38,y+3,title,'b',10.75,teal,limit=W-117)
 txt(R-7,y+3,f'{a}–{b}','m',9.2,teal,'r')
 link(L+30,y-11,R-4,y+9,a)
 y+=22.5
entry('21','Synthesis, new results and publication concordance',1,N)
entry('20','Determination Under Evolution',N+1,N+40)
for j,t,a,b in [
('00','The price of a missing correlation',41,60),('01','Observation, optimization and certification',61,147),('02','Optimization and certification',148,190),('03','Effective finite structural classification',191,201),('04','The calculus of structure',202,250),('05','A structural theory of recoverability',251,294),('06','(Now You See Me) Now You Don’t',295,309),('07','Branch to Find, Magic to Hide',310,342),('08','Geometry Before Coherence',343,354),('09','Spatial motion and a single wave generator',355,363),('10','Conditional Realism, version 18',364,454),('A','How many operations generate a record?',455,469),('B','Three-adic composition',470,484)]:
 entry(j,t,N+a,N+b)
entry('+','Thirteen earlier manuscripts, indexed individually on page 25',N+485,offsets[prio[0]])
entry('P1','Priority study on the three-adic instrument',offsets[prio[0]]+1,offsets[prio[1]])
entry('P2','Priority study on the price of a future observation',offsets[prio[1]]+1,starts)
y+=20;tag(L,y,'ALL 17 PUBLIC RECORDS     /     PAGE 25',25);tag(R,y,'RANKING     /     PAGE 03',3,'r')
y+=35
par('Devin J. Wright is the author of the underlying research. This new working synthesis, its proposed extensions, illustrations and backchecks were prepared with OpenAI assistance. Each retained manuscript keeps its authorship, acknowledgments, assumptions and citations. The assessment is editorial.',f=11.55)
par('The linked register gives access to the public deposits. This private compilation has no separate Zenodo identifier. Inclusion records a connection to the research program and does not establish peer review.',f=11.45)
done()
print('content baselines',heights)
assert p==N and max(heights)<=789
c.save()

# Add navigation to both variants, resolving each original named destination to its own page.
# Rebuild links from source page indices so reused TeX destination names cannot collide.
def addlink(dest,page,rect,t):
 assert 1<=page<=len(dest)
 data={'from':fitz.Rect(rect)}
 if isinstance(t,str):data.update(kind=fitz.LINK_URI,uri=t)
 else:
  assert 1<=t<=len(dest),(page,t)
  data.update(kind=fitz.LINK_GOTO,page=t-1,to=fitz.Point(0,0),zoom=0.)
 dest[page-1].insert_link(data)
def writepdf(islong):
 doc=fitz.open('raw.pdf');toc0=[q[:] for q in toc]
 meta=doc.metadata
 if islong:
  meta['title']='NIGHTFALL   /   Integrated Reader 21.1   /   What a Record Preserves'
  for f in fns:
   assert offsets[f]==len(doc)
   origin=fitz.open(f)
   off=len(doc)
   doc.insert_pdf(origin,links=False,annots=False,widgets=False)
   prev=1
   if f!=primary:
    if f in prio:
     if f==prio[0]:toc0.append([1,'Priority studies   /   December 26 and 27',off+1])
     toc0.append([2,sections[f],off+1]);prev=2
    else:
     if f==fns[1]:toc0.append([1,'Additional manuscripts   /   November and December',off+1])
     a=next(r for r in rr if r['file']==f)
     toc0.append([2,f"{a['entry']:02}   /   "+sections[f],off+1]);prev=2
   for v,q,s in origin.get_toc():
    assert 1<=s<=len(origin)
    toc0.append([v+(0 if f==primary else prev),q,s+off])
   for pg in origin:
    dest=doc[off+pg.number]
    for src in pg.get_links():
     act={'from':src['from']}
     if src['kind'] in (1,4):
      assert 0<=src['page']<len(origin)
      act.update(kind=1,page=off+src['page'],to=src.get('to',fitz.Point(0,0)),zoom=0.)
     else:
      assert src['kind']==2
      act.update(kind=2,uri=src['uri'])
     dest.insert_link(act)
   origin.close()
 doc.set_metadata(meta)
 guide={27:2,67:10,87:23,174:23,217:8,228:11,277:23,321:23,336:7,369:7,381:9,390:9,481:10,496:10,511:25,759:10,770:10}
 for np,rect,t in links:
  if not islong and t>N:
   if np==N:t=guide[t]
   else:t=next(r['url'] for r in rr if r['start']==t)
  addlink(doc,np,rect,t)
 for i in range(1,N+1):
  if i>1:addlink(doc,i,(L-1,20,L+120,43),1)
 doc.set_toc(toc0,collapse=2 if not islong else 1)
 doc.set_pagemode('UseOutlines' if islong else 'UseNone')
 doc.save(big if islong else short,garbage=2,deflate=True,no_new_id=True)
 doc.close()
writepdf(False);writepdf(True)
print('Ready',big.name,short.name)

