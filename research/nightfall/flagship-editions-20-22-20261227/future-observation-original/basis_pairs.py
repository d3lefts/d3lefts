"""Computational-basis replay of the message lower bound. Requires NumPy.
No Pauli expansion. All complex floats represent exact small Gaussian integers.
Rows and columns can be permuted and transposed to fix the first program.
"""
from itertools import permutations
import numpy as np
def check(x):
    if not x:raise ValueError('failed test')
m=np.zeros((512,512),dtype=complex)
for i in range(512):
    for j in range(512):
        v=bin(i^j)[2:].zfill(9)
        if v.count('1')==4 and ('000' in (v[0:3],v[3:6],v[6:9])) and '000' in (v[::3],v[1::3],v[2::3]):
            m[i,j]=1
check(np.all(m.sum(1)==9))
def coeffs(p):
    if p is None:return (4*m,np.zeros_like(m),np.zeros_like(m))
    a,b=p
    # Arrange row and column indexes into blocks for the two active sites.
    axes=[a,b]+[k for k in range(9) if k not in p]
    I=np.arange(512).reshape((2,)*9).transpose(axes).reshape(4,128)
    fixed=np.zeros_like(m); edge=np.zeros_like(m)
    g=[(0,0,1+1j),(0,1,1-1j),(1,0,1-1j),(1,1,1+1j)]
    for r,c,t in g:
        for u,v,s in g:
            fixed[np.ix_(I[c],I[v])]+=t.conjugate()*s*m[np.ix_(I[r],I[u])]
        edge[np.ix_(I[c],I[2])]+=2*t.conjugate()*m[np.ix_(I[r],I[2])]
    fixed[np.ix_(I[2],I[2])]+=4*m[np.ix_(I[2],I[2])]
    fixed[np.ix_(I[3],I[3])]+=4*m[np.ix_(I[0],I[0])]
    return fixed,edge+edge.conj().T,1j*(edge-edge.conj().T)
refs={p:coeffs(p)for p in (None,(0,1),(0,4))}
forms=set();cnt=0
for q in [None]+list(permutations(range(9),2)):
    u=coeffs(q)
    for p,v in refs.items():
        if p==q: continue
        L=np.stack([(a-b).ravel()for a,b in zip(u,v)])
        g=L@L.conj().T/512
        check(np.all(g==np.rint(g.real)))
        a,b,c,d,e,f=map(int,g.real[np.triu_indices(3)])
        check(e==0 or abs(e)<=d)
        check(d==f and a+d-abs(e)>32 and (a+d-abs(e)-32)**2>4*(b*b+c*c))
        forms.add((a,b,c,d,e,f))
        cnt+=1
check(cnt==216 and len(forms)==32)
print('PASS independent computational basis, 216 comparisons after symmetry, 32 forms')

