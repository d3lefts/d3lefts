"""Cover figure. Each large cell fixes two row indices. Its three marks satisfy c1-r1 = c2-r2 (mod 3)."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from pathlib import Path
import os
os.chdir(Path(__file__).parent)
for k,f in [('l','lora/Lora_400Regular'),('i','lora/Lora_400Regular_Italic'),('s','dm-sans/DMSans_400Regular'),('b','dm-sans/DMSans_700Bold'),('m','dm-mono/DMMono_400Regular')]:pdfmetrics.registerFont(TTFont(k,'fonts/'+f+'.ttf'))
w,h=A4
c=Canvas('cover.pdf',pagesize=A4,invariant=1)
c.setTitle('NIGHTFALL · Recovery, Optimization, and Certification')
navy='#081E30';mint='#88E6CF';paper='#FCF5E7';orange='#FFAA6C';slate='#A4C3CD'
def text(x,y,t,style='s',size=11,color=paper,align='l',ls=0):
 a=c.beginText();width=pdfmetrics.stringWidth(t,style,size)+(len(t)-1)*ls
 if align=='r':x-=width
 if align=='c':x-=width/2
 assert -1<x and x+width<=w
 a.setTextOrigin(x,h-y);a.setCharSpace(ls);a.setFont(style,size);a.setFillColor(HexColor(color));a.textOut(t);a.setCharSpace(0);c.drawText(a)
def line(x,y,u,v,col,width=.6):
 c.setStrokeColor(HexColor(col));c.setLineWidth(width);c.line(x,h-y,u,h-v)
def circle(x,y,r,col):
 c.setFillColor(HexColor(col));c.circle(x,h-y,r,stroke=0,fill=1)
def box(x,y,a,b,col):
 c.setFillColor(HexColor(col));c.rect(x,h-y-b,a,b,stroke=0,fill=1)
box(0,0,w,h,navy)
text(46,48,'NIGHTFALL','b',15.5,mint,ls=3.1)
text(w-47,48,'RESEARCH     /     22','m',10,slate,'r',.9)
line(46,66,w-47,66,'#436579')
text(43,146,'Recovery,','l',54)
text(43,206,'Optimization,','l',54)
text(43,266,'and Certification','l',54)
text(47,318,'A unified theory of distinguishability','i',24,mint)
line(46,358,w-47,358,'#436579')
for i in range(3):
 for j in range(3):
  xx=47+105*j;yy=390+105*i
  box(xx,yy,98,98,'#10364B')
  for p in range(3):
   for q in range(3):
    X=xx+49+27*(q-1);Y=yy+49+27*(p-1)
    if (p-i)%3==(q-j)%3:
     z=(p-i)%3;circle(X,Y,7.3,[mint,orange,paper][z])
    else:circle(X,Y,2.55,'#456577')
for ii,(v,t) in enumerate([('603','reports to buy'),('27','pairs to prove the price'),('81','pairs to test every menu')]):
 y=431+103*ii
 text(390,y,v,'l',34,[mint,orange,paper][ii])
 text(391,y+22,t,'s',12,slate)
 if ii<2:line(391,y+43,w-47,y+43,'#365469')
line(46,729,w-47,729,'#436579')
text(47,769,'Devin J. Wright','b',16,paper)
text(w-47,769,'27 DEC 2026','m',10,mint,'r',1)
text(47,795,'NIGHTFALL Research     /     Working manuscript','s',10.5,slate)
c.showPage();c.save()

