"""Regenerate the two vector figures from the exact formulas in the text.
Only this optional step needs reportlab. The TeX source ships with both PDFs.
"""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sqrt
INK='#142F43'; TEAL='#00665E'; LIGHT='#CEE0DE'; ACC='#A63F1A'; GRAY='#445B69'
def line(c,x,y,u,v,col=LIGHT,l=.65):
    c.setStrokeColor(HexColor(col)); c.setLineWidth(l); c.line(x,y,u,v)
def label(c,x,y,s,font='Helvetica',sz=10,col=INK,align='center'):
    c.setFillColor(HexColor(col)); c.setFont(font,sz)
    {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[align](x,y,s)
def dot(c,x,y,square=False,rad=3.35):
    c.setFillColor(HexColor(ACC if square else TEAL))
    if square:c.rect(x-rad,y-rad,2*rad,2*rad,fill=1,stroke=0)
    else:c.circle(x,y,rad,fill=1,stroke=0)
def orders():
    c=Canvas('orders.pdf',pagesize=(466,160),invariant=1)
    c.setTitle('Attainable pairs of orders')
    for ix,(tag,origin,m,sites) in enumerate([('D1',6,1,18),('D2',11,2,35),('D4',21,4,69)]):
        middle=75+ix*157
        label(c,middle,145,tag[0],'Helvetica-Oblique',12)
        label(c,middle+7,142,tag[1],'Helvetica',8)
        left=middle-40; right=middle+40; bottom=31; top=111
        for i in range(m+1):
            xp=left+80*i/m; yp=bottom+80*i/m
            line(c,xp,bottom,xp,top);line(c,left,yp,right,yp)
            label(c,xp,bottom-15,str(origin+i),sz=9,col=GRAY)
            label(c,left-10,yp-3,str(origin+i),sz=9,col=GRAY,align='right')
        label(c,middle,129,str(sites)+' qubits',sz=9.6,col=GRAY)
        label(c,left-28,68,'Q','Helvetica-Oblique',10)
        label(c,middle,2.5,'K','Helvetica-Oblique',10)
        for a in range(m+1):
            for b in range(m+1):
                if m!=1 and a>b:continue
                dot(c,left+80*a/m,bottom+80*b/m,b==0)
    c.showPage();c.save()
def profile():
    c=Canvas('profiles.pdf',pagesize=(450,166),invariant=1)
    c.setTitle('Exact two-block recovery regions')
    x0,y0=38,26
    def X(x):return x0+140*x
    def Y(y):return y0+128*y
    p=c.beginPath();p.moveTo(X(0),Y(0));p.lineTo(X(1),Y(0));p.lineTo(X(1),Y(1))
    p.curveTo(X(2/3),Y(1/3),X(1/3),Y(0),X(0),Y(0))
    c.setFillColor(HexColor('#DCEDE8'));c.drawPath(p,fill=1,stroke=0)
    for a,t in enumerate(['0','0.5','1']):
        v=a/2
        line(c,X(v),Y(0),X(v),Y(1));line(c,X(0),Y(v),X(1),Y(v))
        label(c,X(v),Y(0)-13,t,sz=9,col=GRAY)
        label(c,X(0)-8,Y(v)-3,t,sz=9,col=GRAY,align='right')
    label(c,12,85,'y','Helvetica-Oblique',11)
    label(c,X(.5),1.5,'x','Helvetica-Oblique',11)
    c.setStrokeColor(HexColor(TEAL));c.setLineWidth(1.4)
    c.bezier(X(0),Y(0),X(1/3),Y(0),X(2/3),Y(1/3),X(1),Y(1))
    c.saveState();c.setDash([3,2]);line(c,X(0),Y(0),X(1),Y(1),INK,1.1);c.restoreState()
    u=1/sqrt(2)
    line(c,X(u),Y(.5),X(u),Y((15+17*sqrt(2))/64),ACC,.9)
    dot(c,X(u),Y(.5));dot(c,X(u),Y((15+17*sqrt(2))/64),True)
    label(c,208,135,'Two blocks at the same x','Helvetica-Bold',11,INK,'left')
    for r,(s,q,val) in enumerate([('Product phase',False,'y = 0.5000'),('Coupled phase',True,'y = 0.6100')]):
        y=107-22*r
        dot(c,212,y+3.1,q)
        label(c,225,y,s,'Helvetica',10,INK,'left')
        label(c,421,y,val,'Helvetica',10,INK,'right')
    line(c,208,69,421,69)
    label(c,208,49,'Shading shows all product phases.','Helvetica',9.9,GRAY,'left')
    label(c,208,35,'Coupling fills the area below the dashed line.','Helvetica',9.9,GRAY,'left')
    c.showPage();c.save()
if __name__=='__main__':
    orders();profile()
