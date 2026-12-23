# Exact check of the distance-saturation criterion on small binary codes.
# (i) minimum-weight codewords span C; (ii) every minimum-weight support is an information set
# (no nonzero codeword supported in its complement); h_D = least w such that dual words of weight <= w span C^perp.
# Prediction (from Branch Sandwich + distance lower bound): K_s = K_Cl = max(h_D, d) whenever (i),(ii) hold.
from itertools import product
def span(gens, n):
    S={0}
    for g in gens:
        S|={s^g for s in S}
    return S
def rank(vs):
    basis=[]
    for v in vs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
wt=lambda x: bin(x).count('1')
def code_from_gens(gens,n): return span(gens,n)
def dual(C,n): return {u for u in range(1<<n) if all(wt(u&c)%2==0 for c in C)}
def analyse(name,gens,n):
    C=code_from_gens(gens,n); k=rank(list(C)); nz=[c for c in C if c]
    d=min(wt(c) for c in nz); mins=[c for c in nz if wt(c)==d]
    i_ok = rank(mins)==k
    full=(1<<n)-1
    ii_ok = all(not any(c and (c & ~(full^m) & full)==c for c in nz if c!=0 and (c & m)==0) for m in mins)
    # simpler: no nonzero codeword disjoint from m
    ii_ok = all(all((c & m)!=0 for c in nz) for m in mins)
    D=dual(C,n); kd=rank(list(D))
    hD=None
    for w in range(1,n+1):
        if rank([u for u in D if u and wt(u)<=w])==kd: hD=w; break
    if kd==0: hD=0
    pred = max(hD,d) if (i_ok and ii_ok) else None
    return dict(code=name,n=n,k=k,d=d,min_words=len(mins),i=i_ok,ii=ii_ok,hD=hD,predicted_K=pred)
def tensor(g1,n1,g2,n2):
    gens=[]
    for a in g1:
        for b in g2:
            m=0
            for i in range(n1):
                if a>>i&1:
                    for j in range(n2):
                        if b>>j&1: m|=1<<(i*n2+j)
            gens.append(m)
    return gens,n1*n2
def bits(s): return int(s[::-1],2)
rep=lambda n:([ (1<<n)-1 ],n)
ev3=([bits('110'),bits('011')],3)
ham=([bits('1101000'),bits('0110100'),bits('0011010'),bits('0001101')],7)
simp=([bits('1001011'),bits('0101110'),bits('0010111')],7)   # dual of the Hamming code above
rm13=([bits('11111111'),bits('01010101'),bits('00110011'),bits('00001111')],8)
cases=[('Repetition[4,1,4]',)+rep(4),('Even[3,2,2]',)+ev3,('Hamming[7,4,3]',)+ham,('Simplex[7,3,4]',)+simp,('RM(1,3)',)+rm13,
       ('[3,2,2]^2',)+tensor(*ev3,*ev3),('Simplex x [3,2,2]',)+tensor(*simp,*ev3),('Rep3 x Simplex',)+tensor(*rep(3),*simp)]
table={'Repetition[4,1,4]':4,'Even[3,2,2]':3,'Hamming[7,4,3]':4,'Simplex[7,3,4]':4,'RM(1,3)':5,'[3,2,2]^2':4}
for name,g,n in cases:
    r=analyse(name,g,n); r['Branch_table_K']=table.get(name,'-'); print(r)
# tensor lemma: min-weight words of C1 (x) C2 are exactly products of min-weight words
def minwords(g,n):
    C=span(g,n); nz=[c for c in C if c]; d=min(wt(c) for c in nz); return {c for c in nz if wt(c)==d},d
for (a,b) in [(ev3,ev3),(simp,ev3),(rep(3),simp),(ev3,simp)]:
    M1,_=minwords(*a); M2,_=minwords(*b); G,N=tensor(*a,*b); MT,_=minwords(G,N)
    prods={tensor([x],a[1],[y],b[1])[0][0] for x in M1 for y in M2}
    print('tensor lemma', a[1],'x',b[1], 'min words', len(MT), '== products', MT==prods)
