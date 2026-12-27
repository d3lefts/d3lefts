"""Integer proof of the joint cost with unknown program name.
Construct the Pauli expansion of each of the 73 pulled-back scores at 1, -1 and i.
Only Python builtins are used. Each ordinary complex number below has small
Gaussian-integer coordinates. We use integer pairs for all calculations.
"""
from itertools import product,permutations,combinations
from collections import Counter
def check(x):
    if not x:raise ValueError('failed check')
o=(0,0)
def conj(x):return (x[0],-x[1])
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def tot(items):
    x=y=0
    for a,b in items:x+=a;y+=b
    return x,y
def mat(f):return [[f(i,j)for j in range(4)] for i in range(4)]
def pauli(t,i,j):
    return [(int(i==j),0),(int(i!=j),0),(0,i-j),((1-2*i)*int(i==j),0)][t]
def tensor(p,q):
    return mat(lambda i,j:mul(pauli(p,i//2,j//2),pauli(q,i%2,j%2)))
def sandwich(K,P):
    return mat(lambda i,j:tot(mul(conj(K[u][i]),mul(P[u][v],K[v][j]))
                       for u,v in product(range(4), repeat=2)))
def table(z):
    A=[[(1,1),(1,-1),o,o],[(1,-1),(1,1),o,o],[o,o,mul((2,0),z),o],[o,o,o,o]]
    B=mat(lambda i,j:(2*int(i==0 and j==3),0))
    H={}
    for a,b in product(range(2),repeat=2):
        blocks=[sandwich(K,tensor(a,b))for K in (A,B)]
        res={}
        for c,d in product(range(4),repeat=2):
            P=tensor(c,d)
            x,y=tot(mul(P[j][i],M[i][j])for M in blocks for i,j in product(range(4),repeat=2))
            check(x%4==0 and y==0)
            if x:res[c,d]=x//4  # Pauli coefficients of four times the pullback
        H[a,b]=res
    check(H[0,0]=={(0,0):4} and H[0,1]=={(0,1):2,(3,1):2})
    # Every X on a control leaves zero diagonal there.
    check(all(c in [1,2]for b in [0,1]for c,d in H[1,b]))
    return H
R=[tuple(int(i//3!=r and i%3!=c)for i in range(9))for r,c in product(range(3),repeat=2)]
calls=[None]+list(permutations(range(9),2))
def expand(call,H):
    # 72 L = 4(I + sum X_R). Common identity is omitted in differences.
    if call is None:return {v:4 for v in R}
    M=Counter()
    i,j=call
    for r in R:
        for (a,b),x in H[r[i],r[j]].items():
            w=list(r);w[i]=a;w[j]=b
            M[tuple(w)]+=x
    return M
def combine(M,N,s,d=1):
    out={}
    for w in set(M)|set(N):
        x=M.get(w,0)+s*N.get(w,0)
        check(x%d==0)
        if x:out[w]=x//d
    return out
def dot(a,b):return sum(x*b.get(k,0)for k,x in a.items())
tabs=list(map(table,[(1,0),(-1,0),(0,1)]))
vectors=[]
for p in calls:
    r,s,t=[expand(p,T)for T in tabs]
    a=combine(r,s,1,2)
    vectors.append((a,combine(r,a,-1),combine(t,a,-1)))
forms=set();count=0
for p,q in combinations(vectors,2):
    u,v,w=[combine(a,b,-1)for a,b in zip(p,q)]
    A,B,C,D,E,F=dot(u,u),dot(u,v),dot(u,w),dot(v,v),dot(w,w),dot(v,w)
    forms.add((A,B,C,D,E,F))
    check(D==E)
    m=A+D-abs(F)-32
    check(m>0 and m*m>4*(B*B+C*C))
    count+=1
check(count==2628 and len(forms)==32)
print('PASS crossing update, quiet and reset contributions, 3 interpolation phases')
print('PASS 2628 program pairs, 32 squared-norm forms, uniform lower bound > 32 at scale 72')
print('PASS 73 distinct messages required below 1/36, hence 4 fixed-length trits')

