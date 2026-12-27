"""Rebuild the vector cover with ReportLab and the indicated OFL fonts.
Complete ready-made art is included. The diagrams use the actual three masks."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics as metrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from pathlib import Path
import os
fonts=Path(os.environ.get('NF_FONTS',str(Path(__file__).resolve().parent/'fonts')))
for a,f in [('l','lora/Lora_400Regular'),('t','lora/Lora_400Regular_Italic'),('b','dm-sans/DMSans_700Bold'),('s','dm-sans/DMSans_400Regular'),('m','dm-mono/DMMono_400Regular')]:
 metrics.registerFont(TTFont(a,str(fonts/(f+'.ttf'))))
w,h=A4
c=Canvas('cover.pdf',pagesize=A4,invariant=1)
c.setTitle('Determination Under Evolution')
navy='#081E32';mint='#8EE5D2';ink='#F7F3E9';gold='#FFA360';gray='#9DC1CD'
def fill(a):c.setFillColor(HexColor(a))
def txt(x,y,s,style,size,color=ink,align='l',tracking=0):
    tw=metrics.stringWidth(s,style,size)+tracking*(len(s)-1)
    if align=='r':x-=tw
    if align=='c':x-=tw/2
    t=c.beginText(x,y);t.setFont(style,size);t.setCharSpace(tracking);fill(color);t.textOut(s);c.drawText(t)
def line(x,y,u,v,col='#375268',thick=.5):
    c.setStrokeColor(HexColor(col));c.setLineWidth(thick);c.line(x,y,u,v)
def poly(v,col,edge=None,thick=.6):
    p=c.beginPath();p.moveTo(*v[0])
    for x,y in v[1:]:p.lineTo(x,y)
    p.close();fill(col)
    if edge:c.setStrokeColor(HexColor(edge));c.setLineWidth(thick)
    c.drawPath(p,stroke=int(bool(edge)),fill=1)
fill(navy);c.rect(0,0,w,h,stroke=0,fill=1)
txt(48,786,'NIGHTFALL', 'b',14,mint,tracking=3.7)
txt(w-49,786,'RESEARCH   /   20', 'm',10,gray,'r',1.6)
line(48,768,w-48,768,'#538090')
txt(46,691,'Determination', 'l',57)
txt(46,627,'Under Evolution','l',57)
txt(49,582,'The Price of a Future Observation','t',23,mint)
def pt(i,j,k):
    return w*.5+63*(j-i), 397-k*101+25*(2-j-i)+60
for x in [0,1,2]:
 for y in [0,1,2]:
    a,b=pt(x,y,2);line(a,b-8,a,b+222,'#24455C',.54)
for k in [2,1,0]:
 for r in range(3):
  for j in range(3):
    x,y=pt(r,j,k)
    p=[(x-58,y),(x,y+23),(x+58,y),(x,y-23)]
    if k==r and r!=j:
        c.setDash(2,2)
        for a,b in zip(p,p[1:]+p[:1]):line(*a,*b,'#638DA0',.66)
        c.setDash()
    else:
        color=gold if k==r else ['#48B7B5','#268E9B','#267589'][k]
        edge='#FFCE94' if k==r else ['#A7E1D7','#66CCCE','#70AABA'][k]
        poly([(a,b-4)for a,b in p],'#B86338' if k==r else '#164A60')
        poly(p,color,edge)
        fill(navy if k==r else edge);c.circle(x,y,2.3,fill=1,stroke=0)
 for s in [-1,1]:
    px=w*.5+s*190
    if s>0:
        line(px,457-101*k,w-65,457-101*k)
        txt(w-48,454-101*k,'0'+str(k+1),'m',8.2,gray,'r')
    else:line(48,457-101*k,px,457-101*k)
txt(w/2,148,'THREE INPUT REGIONS   /   ONE LATER CHOICE', 'm',9.1,gray,'c',1.15)
line(48,115,w-48,115,'#538090')
txt(48,70,'Devin J. Wright','l',19)
txt(w-48,71,'26 DECEMBER 2026', 'm',9.5,ink,'r',1)
c.showPage();c.save()

