#!/usr/bin/env python3
"""Exact finite table check for BS(2,3)=<a,t | t a^2 t^-1=a^3>.
Uses Britton's lemma; does not certify the general channel theorems.
Encoding: a=1, a^-1=-1, t=2, t^-1=-2.
"""
from itertools import product
WORDS = [(), (1,), (2,), (1,1), (1,1,1), (2,1,-2)]
EXPECTED = [
 [0,1,2,3,4,5], [1,3,6,4,7,8], [2,9,10,11,12,13],
 [3,4,14,7,15,16], [4,7,11,15,17,18], [5,19,9,20,18,4],
]

def inverse(w): return tuple(-x for x in reversed(w))

def reduce_britton(w):
    exponents, stable = [0], []
    for z in w:
        if abs(z)==1: exponents[-1]+=z
        else: stable.append(z//2); exponents.append(0)
    while True:
        for i in range(len(stable)-1):
            if stable[i]==-stable[i+1]:
                den,num=(2,3) if stable[i]==1 else (3,2)
                if exponents[i+1]%den==0:
                    exponents[i:i+3]=[exponents[i]+exponents[i+1]//den*num+exponents[i+2]]
                    stable[i:i+2]=[]
                    break
        else: return stable, exponents

def equal(u,v):
    s,e=reduce_britton(u+inverse(v))
    return not s and e==[0]

def main():
    reps=[]; M=[]
    for u in WORDS:
        row=[]
        for v in WORDS:
            w=u+v
            j=next((j for j,r in enumerate(reps) if equal(w,r)),None)
            if j is None: j=len(reps); reps.append(w)
            row.append(j)
        M.append(row)
    assert M==EXPECTED
    for i,j,k,l in product(range(6),repeat=4):
        assert (M[i][j]==M[k][l])==equal(WORDS[i]+WORDS[j],WORDS[k]+WORDS[l])
    assert len(reps)==21
    assert all(len(set(row))==6 for row in M)
    assert all(len(set(col))==6 for col in zip(*M))
    assert all(M[i][0]==M[0][i] for i in range(6))
    assert M[1][1]==M[3][0] and M[3][1]==M[4][0]
    assert M[2][3]==M[4][2] and M[5][2]==M[2][1]
    assert M[5][1]!=M[1][5]
    witness=reduce_britton(WORDS[5]+WORDS[1]+inverse(WORDS[1]+WORDS[5]))
    assert witness==([1,-1,1,-1],[0,1,1,-1,-1])
    for row in M: print(*row)
    print('PASS: 1296 ordered cell comparisons, 21 blocks, all row/column injectivity and presentation constraints.')
    print('Cross-block word (u a)(a u)^-1: Britton-reduced form',witness)
if __name__=='__main__': main()
