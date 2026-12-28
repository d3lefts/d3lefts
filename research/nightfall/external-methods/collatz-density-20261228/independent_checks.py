#!/usr/bin/env python3
"""Independent finite controls for Banthia's 2026 fast Collatz interval theorem.

No claims about the all-N bound or the Lean proof. Standard-library only.
Optional: pass the upstream, immutable k4/paths.csv to compare every row.
"""
import argparse
import csv
import hashlib
import itertools
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path

def ln_unit(p, q, terms=24):
    # For 1<=p/q<=2, ln(p/q)=2*sum (r^(2j+1)/(2j+1)),
    # r=(p-q)/(p+q)<=1/3. Tail bounded geometrically.
    assert q <= p <= 2*q
    r = F(p-q, p+q)
    power = r
    total = F(0)
    for j in range(terms):
        total += power / (2*j+1)
        power *= r*r
    lo = 2*total
    hi = lo + 2*power / ((2*terms+1)*(1-r*r))
    return lo, hi

L2, U2 = ln_unit(2,1)
def ln_interval(n):
    k = n.bit_length()-1
    lo, hi = ln_unit(n, 1 << k)
    return k*L2+lo, k*U2+hi

def deadlines(n):
    a,b=ln_interval(n)
    v=[]
    for c in (F(521409,50000),F(173803,50000)):
        l,u=(c*a).__floor__(),(c*b).__floor__()
        assert l==u, (n,c,l,u)
        v.append(l)
    return v

def first_hit(n, cap):
    path=[n]
    for _ in range(cap):
        if path[-1]==1: break
        x=path[-1]
        path.append(x//2 if x%2==0 else 3*x+1)
    return path if path[-1]==1 else None

def odd_orbit(n, cap):
    path=[n]
    cost=0
    for _ in range(cap):
        if path[-1]==1: break
        x=3*path[-1]+1
        e=(x&-x).bit_length()-1
        cost += 1+e
        path.append(x>>e)
    return (path,cost) if path[-1]==1 else None

def fast(n):
    ordinary,odd=deadlines(n)
    path=first_hit(n,ordinary)
    compressed=odd_orbit(n,odd)
    a=path is not None and sum(x%2 for x in path[:-1])<=odd
    b=compressed is not None and compressed[1]<=ordinary
    assert a==b,(n,path,compressed)
    if a:
        ys=[x for x in path if x%2]
        assert (ys,len(path)-1)==compressed
        assert len(set(path[:-1]))==len(path)-1
        return ys,len(path)-1
    return None

def finite_orbits(csv_path):
    allfast={x:r for x in range(1,10000,2) if (r:=fast(x)) is not None}
    # Prefix sum tests every strict band N/3<x<N, including N=0,1,2,3.
    prefix=[0]
    for i in range(10000):
        prefix.append(prefix[-1]+int(i in allfast))
    counts=[prefix[n]-prefix[n//3+1] if n>=2 else 0 for n in range(10001)]
    # At N=1, 0<x<1; at N=0 the interval is empty.
    assert counts[:4]==[0,0,1,0]
    assert all(c>0 for c in counts[4:])
    assert all(n <= (1<<54604)*counts[n] for n in range(4,10001))
    print(f"5000 independent dual-clock comparisons; {len(allfast)} successful odd starts <10000; 9997 unrounded finite bands N=4..10000 nonempty")
    print("D(0..3) =",counts[:4],"; D(3072) =",counts[3072],"; D(10000) =",counts[10000])
    selected={n:r for n,r in allfast.items() if 1024<n<3072}
    ends={n:max(i for i,x in enumerate(ys) if x>1024) for n,(ys,t) in selected.items()}
    rows=[]
    live=0
    anchor_groups=Counter()
    high_values=set()
    for n,(ys,t) in selected.items():
        high=[v for v in ys if v>1024]
        live+=len(high);high_values.update(high)
        last=ys[ends[n]]
        anchor_groups[last]+=1
        rows.append([str(n),str(len(ys)-1),str(t),str(last)," ".join(map(str,ys))])
    assert (len(rows),live,len(anchor_groups))==(541,2457,136)
    assert all(sum(x in anchor_groups for x in ys)==1 and ys[ends[n]] in anchor_groups for n,(ys,t) in selected.items())
    print("N=3072, 541 qualifying starts; 2457 high odd visit occurrences; 136 canonical last-high anchors")
    print("Distinct raw high vertices",len(high_values),"; repeated visits removed",live-len(rows),"; largest anchor fiber",max(anchor_groups.values()))
    print("Anchor fiber histogram",dict(sorted(Counter(anchor_groups.values()).items())))
    if csv_path:
        raw=Path(csv_path).read_bytes()
        assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()=="0def41aac07fa2c53e571639a6f44567b9c685a6"
        supplied=list(csv.reader(raw.decode("ascii").splitlines()))
        assert supplied[0]==["start","odd_steps","ordinary_steps","last_above_1024","odd_path"]
        assert supplied[1:]==rows
        print("All 541 pinned source CSV rows independently matched, including exact clocks and odd paths")
    # First threshold drop is not the last high visit.
    p=odd_orbit(19,100)[0]
    assert p==[19,29,11,17,13,5,1]
    assert next(i for i,v in enumerate(p) if v<16)==2 and max(i for i,v in enumerate(p) if v>=16)==3

def arithmetic():
    # Exact finite arithmetic for the manuscript's constants, not its premise bounds.
    # ln 10 = ln 2 + ln 5 = 3 ln 2 + ln(5/4); use rational enclosure.
    a,b=ln_unit(5,4)
    low,high=L2/(3*U2+b),U2/(3*L2+a)
    for p,d in [(414806,124870),(65536,19729),(54604,16438)]:
        assert (p*low).__floor__()==(p*high).__floor__()==d-1
    assert 256 < 54604 < 65536
    assert 414806-54604==360202
    assert sum([771,19797,33902,120,14])==54604
    assert sum([2167,2802,3664,4811,6353])==19797
    f=F(732,1000*(2**24))
    for q in ["1.350728","1.557629","1.998978","2.713993","3.625490"]:
        f=F(q)*f*f
    assert f<=F(131,100*(2**762))<F(1,10**229)
    cap=(2**753)*F(190476,10**6)*F(2,3)*F(131,100*(2**762))
    assert cap<=F(325,10**6)
    surviving=F(342,10**6)-cap
    assert surviving>=F(17,10**6)
    # g(y) <= 1.04*2^755/y, so surviving reciprocal mass >= 2^-771.
    assert surviving/(F(104,100)*(2**755))>=F(1,2**771)
    assert 15257+1 <= 2**14
    print("Exact arithmetic: digit lengths, K=4 threshold, density exponent, five pair-recursions, class-mass cap and positive reserve PASS")

def graph_controls():
    # Verify transfer lemma on every deterministic graph f : [0,n)->[0,n), f(0)=0,
    # every possible marked high subset of the non-target states, all first-hit paths.
    graphs=sets=paths=certs=0
    for n in range(2,6):
        for successors in itertools.product(range(n), repeat=n-1):
            fs=(0,)+successors
            graphs+=1
            good={}
            for x in range(n):
                p=[x]
                while p[-1]!=0 and fs[p[-1]] not in p: p.append(fs[p[-1]])
                if p[-1]==0: good[x]=p
            for mask in range(1<<(n-1)):
                high={i for i in range(1,n) if mask>>(i-1)&1}
                anchors={x:max(i for i,y in enumerate(p) if y in high) for x,p in good.items() if high.intersection(p)}
                aset={good[x][i] for x,i in anchors.items()}
                sets+=1
                paths+=len(anchors)
                assert all(sum(y in aset for y in good[x])==1 for x in anchors)
                # For each x, cut at any h steps before its last high value. A
                # certificate is determined by (x,h), not the whole path record.
                records=defaultdict(list)
                for x,i in anchors.items():
                    for h in range(i+1):
                        cut=i-h
                        records[x].append((h,good[x][i],good[x][cut],tuple(good[x][cut:i+1])))
                        certs+=1
                assert all(len(v)==len({r[0] for r in v})<=n-1 for v in records.values())
                assert sum(map(len,records.values()))<=(n-1)*len(records)
    print(f"Deterministic certificate quotient: {graphs} graphs, {sets} high-set cases, {paths} anchored first-hit paths, {certs} cut certificates PASS")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--source-csv")
    a=p.parse_args()
    arithmetic();finite_orbits(a.source_csv);graph_controls()
