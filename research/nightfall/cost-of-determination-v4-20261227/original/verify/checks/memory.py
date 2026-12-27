"""Binary mask calculations behind the fixed-support example."""
from itertools import combinations
from collections import Counter
D=[4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127,64]
C=[127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4]
def dot(x,y):return (x&y).bit_count()%2
def span(vals):
    A={0}
    for v in vals:A|={x^v for x in A}
    return A
def rank(vals):
    piv={}
    for x in vals:
        while x and x.bit_length() in piv:x^=piv[x.bit_length()]
        if x:piv[x.bit_length()]=x
    return len(piv)
def word(M,x):
    return sum(dot(a,x)<<j for j,a in enumerate(M))
def support(M,x):
    return [a for a in M if dot(a,x)]
def eta(M,g):
    A=support(M,g)
    B=span(A)
    h=len(A)
    while len(B)<128:
        B|={x^a for x in B for a in M};h+=1
    return h
def f(x):
    a,b,c,d,e,q,t=((x>>i)&1 for i in range(7))
    return (b*q*(d+t)+b*(a+d)*(a+e)+c*q*(a+e+q)+a*t+c*q+q*t)%2
Gs=[65,68,72,81,93,98,126]
Vs=[1,3,32,60,27,46,43]
for M,minimum,depth in [(D,6,7),(C,9,8)]:
    assert rank(M)==7 and min(len(support(M,g)) for g in range(1,128))==5
    Z=[g for g in range(64,128) if len(support(M,g))<=minimum]
    assert Z==Gs
    for g,v in zip(Z,Vs):
        cols=support(M,g)
        assert len(cols)==minimum and rank(cols)==6 and all(dot(v,a)==0 for a in cols)
    dual=[]
    for k in range(1,5):
        for J in combinations(range(len(M)),k):
            x=0
            for j in J:x^=M[j]
            if not x:dual.append(sum(1<<i for i in J))
    assert rank(dual)==len(M)-7
    assert eta(M,0)==3
    assert min(q for q in range(12) if rank(g for g in range(64) if eta(M,g)<=q)==6)==depth
    print("length, minimum cross, dual rank, internal threshold",len(M),minimum,rank(dual),depth)
for g,v in zip(Gs,Vs):
    for x in range(128):assert f(x)^f(x^g)^f(x^v)^f(x^v^g)==1
flips=[sum(f(x)^f(x^v) for x in range(64)) for v in Vs]
assert flips==[24]*6+[32]
M=[0]*7
for g,v in zip(Gs,Vs):
    for j in range(7):
        if g>>j&1:M[j]^=v
assert M==[38,5,51,16,12,5,0]
assert all(dot(M[i],1<<j)==dot(M[j],1<<i) and (M[i]>>i&1)==0 for i in range(7) for j in range(7))
assert rank([g for g in range(128) if len(support(D,g))<=6])==7
J=span([1,39,43,46,59])
assert J=={x for x in range(64) if not dot(x,34)}
assert all(eta(D,x)<=6 for x in [1,39,43,46,59])
assert rank(list(J)+[27,65])==7
for g in (27,65):
    assert len(support(D,g))<=6
    assert sorted(sum((-1)**((x==0)+(x==g)) for x in c) for c in {frozenset(x^y for y in J) for x in range(128)})==[30,30,32,32]
assert [g for g in range(128) if dot(g,34) and len(support(D,g))<=6]==[27]
assert not (set(D)&{1^x for x in span(support(D,27))})
assert 1 not in span(support(D,65))  # Negative control: the first support misses bit one.
assert dot(68,1)==0 and len(support(D,68))==6 and dot(68,64)
assert eta(D,68)==7
print("minimum supports 14, second differences 896, flip counts",*flips)
print("alternating row masks",*M)
print("Gram and dephasing tests passed")
