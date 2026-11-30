#!/usr/bin/env python3
"""Exact finite hull discovery; independent labeled-mask enumeration in audit_hulls.cpp."""
from itertools import combinations, product
from math import comb, gcd
from pathlib import Path
import json
import subprocess
import tempfile
from check_seed import verify

def require(condition, message):
    if not condition:
        raise ValueError(message)

def facets(points):
    p = sorted(points)
    out = set()
    for a,b,c in combinations(p,3):
        u = [y-x for x,y in zip(a,b)]
        v = [y-x for x,y in zip(a,c)]
        w = (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
        g = gcd(*w)
        if not g:
            continue
        w = tuple(i//g for i in w)
        d = sum(x*y for x,y in zip(w,a))
        vals = [sum(x*y for x,y in zip(w,q)) for q in p]
        if max(vals)==d:
            out.add((*w,d))
        if min(vals)==d:
            out.add((*(-x for x in w),-d))
    return sorted(out)

def lifted(n,m,q,fs):
    e,t,b=q
    E,T,E0,T0=comb(n,2),comb(n,3),comb(m,2),comb(m,3)
    return all(a*E0*e*T+E*T0*(c*t+d*b)<=h*E*T for a,c,d,h in fs)

def box(n):
    E,T=comb(n,2),comb(n,3)
    return product(range((3*E+14)//15,12*E//15+1),range(8*T//20+1),range(8*T//20+1))

def basic(n,q):
    e,t,b=q
    E,T=comb(n,2),comb(n,3)
    d,r=divmod(2*e,n)
    lower=(n-r)*comb(d,2)+r*comb(d+1,2)-(n-2)*e+T
    return t+b>=lower and 3*t<=(n-2)*e and 3*b<=(n-2)*(E-e)

def main():
    root=Path(__file__).parent
    rows=verify(json.loads((root/"ramsey_seed.json").read_text()))
    source6={(r["edges"],r["triangles"],r["independent_triples"]) for r in rows if r["slice"]=="r44_6"}
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/"audit"
        subprocess.run(["c++","-O3","-std=c++17",str(root/"audit_hulls.cpp"),"-o",str(exe)],check=True)
        output=subprocess.check_output([str(exe)],text=True)
    pts={6:set(),7:set()}
    for line in output.splitlines():
        n,*q=map(int,line.split(","))
        pts[n].add(tuple(q))
    require(source6==pts[6],"census and independent enumeration disagree")
    require([len(pts[n]) for n in (6,7)]==[56,124],"point counts")
    f6,f7=facets(source6),facets(pts[7])
    require((len(f6),len(f7))==(11,23),"facet counts")
    for n,expected in [(6,(810,86,514,86)),(7,(2700,280,1860,260))]:
        B=set(box(n))
        H={q for q in B if lifted(n,6,q,f6)}
        C={q for q in B if basic(n,q)}
        require(pts[n]<=H&C,"lift or basic count excludes actual graph")
        got=(len(B),len(H),len(C),len(H&C))
        require(got==expected,"relaxation count")
        print(n,got,"realizable",len(pts[n]))
    for n,expected in [(8,(734,481)),(9,(1879,1216)),(10,(4406,2766)),(12,(18539,11363))]:
        H={q for q in box(n) if basic(n,q) and lifted(n,6,q,f6)}
        J={q for q in H if lifted(n,7,q,f7)}
        require((len(H),len(J))==expected,"two-order lift count")
        print(n,len(H),len(J))
    print("facets6",f6)
    print("facets7",f7)
    print("PASS")
if __name__=="__main__":
    main()
