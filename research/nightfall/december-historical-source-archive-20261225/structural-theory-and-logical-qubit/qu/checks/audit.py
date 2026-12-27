"""Independent exact tests from the eight-page manuscript. Python 3.11+, standard library."""
import collections
import itertools as it
import platform
from functools import reduce
from operator import xor

def check(ok, tag):
    if not ok:
        raise RuntimeError(tag)

def dot(a,b):
    return (a & b).bit_count() % 2

def total(seq):
    return reduce(xor, seq, 0)

def span(vals):
    sub = {0}
    for v in vals:
        if v not in sub:
            sub |= {v ^ w for w in sub}
    return sub

def rank(vals):
    pivots = {}
    for v in vals:
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)

C = (127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4)
D = (4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127,64)
G = (65,68,72,81,93,98,126)
V = (1,3,32,60,27,46,43)
P = tuple(zip(G,V))
univ = range(128)
forms = range(1,128)
E = tuple(1 << j for j in range(7))
O = (3,17,27,31,32,39,49,85,88)
extra = (119,122)

def f(x):
    a,b,c,d,e,q,t = [dot(x,j) for j in E]
    return (b*q*(d+t) + b*(a+d)*(a+e) + c*q*(a+e+q) + a*t+c*q+q*t) % 2

def phases():
    cubic = [4*f(x) for x in univ]
    parity = [(sum(dot(y,x) for y in O)+2*sum(dot(y,x) for y in extra)) % 8 for x in univ]
    return cubic,parity

def second(p,g,v,x):
    return (p[x]-p[x^g]-p[x^v]+p[x^g^v])%8

def verify_witnesses():
    for name,p in zip(('CCZ','parity'),phases()):
        diffs = collections.Counter(second(p,g,v,x) for g,v in P for x in univ)
        check(diffs == {4:896}, (name,diffs))
        print(name, 'second differences mod 8:', dict(diffs))
    mat = [total(v for g,v in P if dot(e,g)) for e in E]
    check(all(dot(mat[j],E[i]) == dot(mat[i],E[j]) for i in range(7)
              for j in range(7)) and all(not dot(row,e) for row,e in zip(mat,E)),'alternation')
    check(total(V)==0,'v sum')
    print('A row masks:',mat,'rank:',rank(mat))

def cost_table(cols,g):
    # All characters covered by the translated support are free. Enumerate sets
    # of extra distinct column types by cardinality. Duplicate types cannot help.
    inside = [a for a in cols if dot(a,g)]
    free = span(inside)
    others = sorted(set(cols)-free)
    costs = {}
    for r in range(8):
        for t in it.combinations(others,r):
            w = total(t)
            for v in free:
                costs.setdefault(w ^ v, len(inside)+r)
        if len(costs)==128:
            return tuple(costs[y] for y in univ)
    raise RuntimeError("not full rank")

def connected_certificate(cols):
    # A minimal dependent set cannot straddle a direct-sum split of the columns.
    # Grow one component from the h site using short minimal relations.
    circuits = []
    for d in range(2,5):
        for t in it.combinations(range(len(cols)),d):
            if total(cols[i] for i in t)==0 and rank(cols[i] for i in t)==d-1:
                circuits.append(set(t))
    covered = {cols.index(64)}
    chosen = []
    while len(covered)<len(cols):
        t=max((t for t in circuits if t & covered),key=lambda a:len(a-covered))
        check(bool(t-covered),'component does not grow')
        covered.update(t)
        chosen.append(tuple(i+1 for i in sorted(t)))
    return chosen

def fourier_nonzero(p,g,l):
    # Exact coefficients in the basis 1,w,w^2,w^3, where w is a primitive 8th root.
    vec = [0]*4
    for x in range(64):
        j = (p[x]-p[x^g]+4*dot(l,x)) % 8
        vec[j%4] += 1 if j<4 else -1
    return any(vec)

def local(cols,b,k):
    print('\nLocal length', len(cols))
    check(rank(cols)==7, 'generator rank')
    dual = []
    dims = []
    for r in range(1,5):
        for t in it.combinations(range(len(cols)),r):
            if total(cols[i] for i in t)==0:
                dual.append(sum(1<<i for i in t))
        dims.append(rank(dual))
    check(dims[-2]<dims[-1]==len(cols)-7,('dual',dims))
    print('Dual ranks at weights 1 to 4:',dims)
    costs = [cost_table(cols,g) for g in univ]
    eta = list(map(max,costs))
    ranks = [rank(g for g in range(64) if eta[g]<=i) for i in range(k+1)]
    check(eta[0]==3 and ranks[-2]<ranks[-1]==6,'internal')
    print('eta(0) =',eta[0], 'private ranks at 0 through',k,':',ranks)
    cross = range(64,128)
    wt = {g:sum(dot(a,g) for a in cols) for g in cross}
    check(min(wt.values())==b and tuple(g for g in cross if wt[g]==b)==G,'cross minimum')
    for g,v in P:
        check([x for x in forms if all(not dot(a,x) for a in cols if dot(a,g))]==[v], 'annihilator')
        check(all(costs[g][l]==b+dot(l,v) for l in univ),'character prices')
    print('Minimum, count, all seven ranks:',b,len(G),[rank(a for a in cols if dot(a,g)) for g in G])
    print('Connected via circuits (one-based sites):',connected_certificate(cols))
    ps = phases()
    for name,p,expected in zip(('constant','cubic','parity','one altered cubic entry'),
            ([0]*128,*ps,[ps[0][0]^4]+ps[0][1:]), (b,b+1,b+1,b)):
        # Test all characters of each minimum cross shift in both directions.
        nz = [(costs[g][l],g,l) for g in G for l in univ if fourier_nonzero(p,g,l)]
        low = min(nz)
        check(low[0]==expected,'Fourier '+name)
        print(name,'nonzero at min weight:',sum(w==b for w,g,l in nz),'first (weight,g,label):',low)
    return costs

def one_block():
    # Different physical column for the lower bound at m=1.
    costs = [cost_table(D,g) for g in univ]
    cross34 = [g for g in univ if dot(34,g) and min(costs[g])<=6]
    check(cross34==[27] and costs[27][1]==costs[27][1^34]==7,'exceptional cut')
    check(rank(g for g in univ if max(costs[g])<=7)==7,'upper for length 18')
    check(rank(g for g in univ if min(costs[g])<=6)==7,'positive phase length 18')
    print('\nD1: shifts crossing 34 at weight <=6:',cross34)
    print('s(27,1), s(27,35):',costs[27][1],costs[27][35])
    print('support of 27:',[a for a in D if dot(a,27)])
    # An S gate at message coordinate 1 gives i^x1. Its derivative at 27 is
    # -i times character 1. On the 34 half, only characters 1 and 35 pair.
    p = [2*(x&1) for x in univ]
    nz = [l for l in univ if sum(1-2*((dot(l,x)+((p[x]-p[x^27]+2)//4))%2)
                                   for x in univ if not dot(34,x))]
    check(nz==[1,35],'alternate half character')
    print('nonzero labels on the 34 half:',nz)
    print('ranks of ordinary spans and fully visible spans at 6,7:',
          [(rank(g for g in univ if min(costs[g])<=k),
            rank(g for g in univ if max(costs[g])<=k)) for k in [6,7]])

def ccz():
    # Evaluate the cubic truth table on each affine square. One signature bit
    # for the XOR of constants and seven bits per linear part.
    def sig(a,b,c):
        vals=[dot(a,x)&dot(b,x)&dot(c,x) for x in univ]
        alpha=0
        for i,(g,v) in enumerate(P):
            k=second(vals,g,v,0)%2
            alpha ^= k
            linear=sum(e for e in E if second(vals,g,v,e)%2 != k)
            alpha |= linear << (1+7*i)
        return alpha
    spaces = set()
    signatures = set()
    for a,b,c in it.combinations(forms,3):
        if a^b^c==0:
            continue
        key=tuple(sorted((a,b,c,a^b,a^c,b^c,a^b^c)))
        if key not in spaces:
            spaces.add(key)
            signatures.add(sig(a,b,c))
    check((len(spaces),len(signatures))==(11811,10969),'CCZ counts')
    check(1 not in signatures,'one-term')
    bad = {s for s in signatures if s^1 in signatures}
    check(not bad,'two-term')
    free = [[2*dot(e,x) for x in univ] for e in E]
    free += [[4*dot(e,x)*dot(d,x) for x in univ] for e,d in it.combinations(E,2)]
    for p in free:
        diff=[[second(p,g,v,x) for x in univ] for g,v in P]
        check(all(len(set(row))==1 and row[0] in [0,4] for row in diff)
              and sum(row[0] for row in diff)%8==0,'free Clifford')
    check(total(sig(*t) for t in [(2,32,8^64),(2,1^8,1^16),(4,32,1^16^32)])==1,
          'three-term positive control')
    print('\nCCZ: subspaces, signatures, translate overlap:',len(spaces),len(signatures),len(bad))
    print('free generators:',len(free),'signature rank:',rank(signatures))

def parity():
    Ys = [set(y for y in forms if dot(y,g) and dot(y,v)) for g,v in P]
    check(all(len(Y)==32 for Y in Ys),'Y sizes')
    check(all(sum(y in Y for Y in Ys)%2==0 for y in forms),'individual parity')
    # Seven binary XORs, no packed parity bit. Within each Y, dot with g
    # recovers cardinality mod 2 from the XOR. Recheck both tests directly.
    tag={y:sum(y<<(7*i) for i,Y in enumerate(Ys) if y in Y) for y in forms}
    sizes=[]
    hits=collections.Counter()
    for Y in Ys:
        tail = sorted(set(forms)-Y)
        matches = collections.defaultdict(list)
        for r in range(3):
            for U in it.combinations(tail,r):
                matches[total(tag[y] for y in U)].append(U)
        # The first three and last three of the increasing six-set have equal XOR.
        bins = collections.defaultdict(list)
        for t in it.combinations(sorted(Y),3):
            bins[total(t)].append(t)
        count=0
        for group in bins.values():
            for a,b in it.combinations(group,2):
                if a[2]>=b[0]:
                    continue
                S=a+b
                count+=1
                for U in matches.get(total(tag[y] for y in S),()):
                    Q=tuple(sorted(S+U))
                    check(all(total(set(Q)&Z)==0 and len(set(Q)&Z)%2==0 for Z in Ys),'direct odd set')
                    hits[Q]+=1
        sizes.append(count)
    check(sum(sizes)==194432 and len(hits)==6,'six-set search')
    print('\nOdd coefficients: six-sets per Y:',sizes,'total',sum(sizes))
    print('Distinct candidates with homogeneous constraints:',len(hits))
    for Q in sorted(hits):
        mi=[len(set(Q)&Y)//2 for Y in Ys]
        print(Q, 'm_i =',mi,'sum =',sum(mi),'multiplicity',hits[Q])
        check(len(Q)==8 and sum(mi)==8,'divided sum')
    print('Positive control m_i:',[len(set(O)&Y)//2 for Y in Ys])

def symbolic(m,perturb=False):
    # Polynomial of the parity of simultaneous choices in independent entries
    # of a symmetric (6m+1)-square matrix. A monomial is a bitset. Products are
    # reduced on the Boolean cube, so repeated variables are idempotent.
    n = 6*m+1
    index = {(i,j):1<<k for k,(i,j) in enumerate(it.combinations_with_replacement(range(n),2))}
    def terms(z,w):
        s={0} # constant coefficient
        for i,j in it.product(z,w):
            t=index[min(i,j),max(i,j)]
            s.symmetric_difference_update({t})
        return s
    def product(A,B):
        out=set()
        for a in A:
            for b in B:
                x=a|b
                if x in out:
                    out.remove(x)
                else:
                    out.add(x)
        return out
    vals=[]
    for j in range(m):
        z=[]
        for u,(g,v) in enumerate(P):
            if perturb and j==u==0:
                v^=2
            z.append(([6*j+i for i in range(6) if g>>i&1],
                      [6*j+i for i in range(6) if v>>i&1]))
        vals.append(z)
    parity_poly=set()
    for combo in it.product(*vals):
        tab=[n-1]+[i for z,w in combo for i in z]
        poly={0}
        for z,w in combo:
            poly=product(poly,terms(tab,w))
        parity_poly ^= poly
    check((parity_poly=={0})!=perturb,'symbolic parity')
    print('m =',m,'entries =',len(index),'choices =',7**m,
          'monomials by degree =', dict(sorted(collections.Counter(t.bit_count() for t in parity_poly).items())),
          'perturbed' if perturb else 'original')

if __name__=='__main__':
    print('Python',platform.python_version())
    verify_witnesses()
    local(C,9,8)
    local(D,6,7)
    one_block()
    ccz()
    parity()
    print('\nParity as a Boolean polynomial in all symmetric entries')
    for m in [1,2,3]:
        symbolic(m)
    symbolic(2,True)
    print('\nAll checks passed.')
