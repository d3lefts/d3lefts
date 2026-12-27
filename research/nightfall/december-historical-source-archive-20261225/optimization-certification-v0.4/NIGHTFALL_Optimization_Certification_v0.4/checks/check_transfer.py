"""Exact arithmetic checks for v0.3. They do not test arbitrary densities or proof systems."""
import runpy
from pathlib import Path
from fractions import Fraction as Q
from itertools import product

windows=runpy.run_path(str(Path(__file__).with_name('check_windows.py')))
compositions,conv,power=(windows[k] for k in ('compositions','conv','power'))
def proj(x,j):
    out={}
    for index,w in x.items():
        if w:out[index[:j]]=out.get(index[:j],0)+w
    return out

def finite_projection():
    tests=0
    for d,n,den in [(2,2,4),(3,2,3),(2,3,2)]:
        cells=list(product(range(n),repeat=d))
        for mass in compositions(den,len(cells)):
            array={k:v for k,v in zip(cells,mass) if v}
            for r in (2,3):
                y=power(array,r)
                assert sum(y.values())==den**r
                for j in range(1,d):
                    a=power(proj(array,j),r)
                    assert a==proj(y,j)
                    support=r*(n-1)+1
                    assert max(a.values())<=support**(d-j)*max(y.values())
                    tests+=1
    return tests

def finite_product():
    n=0
    for w in compositions(4,2):
        p={(i,):v for i,v in enumerate(w) if v}
        for v in compositions(3,3):
            q={(i,):a for i,a in enumerate(v) if a}
            pq={x+y:a*b for x,a in p.items() for y,b in q.items()}
            for r in (2,3,4):
                assert max(power(pq,r).values())==max(power(p,r).values())*max(power(q,r).values())
                n+=1
    return n

def scaling():
    # Integrate mass-one step functions exactly on each mesh.
    # The twofold convolution of uniform cells is a tent with known knots.
    # Half-length cell i starts at -1/4+i/(2*n). Sum-index k peaks one cell later.
    tests=0
    for n in range(1,6):
        for w in compositions(4,n):
            mass=[Q(i,4) for i in w]
            for c in (1,2):
                delta=Q(1,c*n)
                h=[p/delta for p in mass]
                assert sum(h)*delta==1
                start=Q(0) if c==1 else Q(-1,4)
                heights={}
                for k in range(2*n-1):
                    x=2*start+(k+1)*delta
                    val=0
                    for i,j in product(range(n),repeat=2):
                        L=max(start+i*delta,x-start-(j+1)*delta)
                        U=min(start+(i+1)*delta,x-start-j*delta)
                        val+=max(U-L,0)*h[i]*h[j]
                    heights[x]=val
                if c==1:long=heights
                else:
                    assert all(val==2*long[2*x+1] for x,val in heights.items())
                    assert max(heights.values())==2*max(long.values())
                    assert max(heights.values())!=max(long.values())/2
                    tests+=1
    for bound,unit in ((Q(12802,10000),Q(6401,10000)),(Q(1337,1000),Q(6685,10000))):
        assert bound/2==unit
        for d in range(1,13): assert unit*Q(1,2)**(d-1)==bound*Q(1,2)**d
    return tests

def atlas():
    rows=0
    for m in range(1,41):
        weights=[Q(i,m) for i in range(m+1)]
        level=lambda x:min(x,1-x)
        assert max(map(level,weights))==Q(m//2,m)
        assert max(map(level,(weights[0],weights[-1])))==0
        assert min(max(a,1-a) for a in (weights[0],weights[-1]))==1
        rows+=len(weights)
    return rows
if __name__=='__main__':
    assert __debug__
    print('PASS marginal comparisons',finite_projection(),'product comparisons',finite_product(),
          'rescaled step densities',scaling(),'atlas rational weights',atlas())
