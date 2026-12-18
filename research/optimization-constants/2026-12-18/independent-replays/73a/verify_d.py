"""Independent stdlib evaluator of eight compiled certificates (four tetrahedra)."""
import sys, zipfile, hashlib, re, itertools as it
from functools import lru_cache
from collections import Counter
def ck(f,msg):
    if not f: raise ValueError(msg)
class Wire:
    def __init__(self,d): self.d=d; self.i=0
    def n(self):
        x=0
        for _ in range(2048):
            b=self.d[self.i];self.i+=1;x=(x<<7)|(b&127)
            if b<128:return x
        raise ValueError("oversized integer")
    def z(self):
        x=self.n();return -(x//2)-1 if x&1 else x//2
    def count(self,f): return tuple(f() for _ in range(self.n()))
    def end(self): ck(self.i==len(self.d),'trailing payload')
V=tuple(it.product(range(3),repeat=4))
PICKS=((1,2,3),(0,2,3),(0,1,3),(0,1,2))
MATS=tuple(tuple(tuple(int(PICKS[j][a[j]]==i) for j in range(4)) for i in range(4)) for a in V)
PERMS=tuple((p,(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))) for p in it.permutations(range(4)))
def det(A):return sum(s*A[0][p[0]]*A[1][p[1]]*A[2][p[2]]*A[3][p[3]] for p,s in PERMS)
D4=tuple(map(det,MATS))
def encode(a):return 27*a[0]+9*a[1]+3*a[2]+a[3]
shift={}
for c,(a,b) in it.product(range(4),((0,1),(0,2),(1,2))):
    k=((0,1),(0,2),(1,2)).index((a,b))
    for r,(x,y) in enumerate(((a,b),(b,a))):
        shift[(c,k,r)]=tuple(encode(p[:c]+(x if p[c]==y else p[c],)+p[c+1:]) for p in V)
def vand(p,q,s,request):
    tag,e,inv,u=request
    m=(p,-1,-p,1)
    if tag==2:
        ck(all((m[f[1]]+m[f[3]])%q==0 and (m[f[2]]+p*m[f[3]])%q==0 for f in (e,inv)),'nonmodular relabeling')
    if tag==3:ck((p,q,s)==(1,2,-1),'half clause hypothesis')
    if tag in (4,5,6):ck(any(u),'zero width or gauge vector')
    if tag==0:
        fs=[tuple(56-17*sum(A[e[i]][i] for i in range(4)) for A in MATS)]
    elif tag==1:fs=[tuple(50*s*d-q for d in D4)]
    elif tag==2:fs=[tuple(A[1][0]-A[e[1]][e[0]] for A in MATS)]
    elif tag==3:
        j=u[0];i=(j+1)%4
        fs=[tuple(2*A[i][j]-sum(A[i]) for A in MATS)]
    elif tag==4:
        x,y,z=u;h=(0,x,y,x+p*y+q*z)
        fs=[tuple(17+5*abs(h[i]-h[j])-17*(A[e[i]][i]+A[e[j]][j]) for A in MATS) for i in range(4) for j in range(i+1,4)]
    elif tag==5:
        x,y,z=u;h=(0,x,y,x+p*y+q*z)
        a=[tuple(det(A[:i]+(h,)+A[i+1:]) for A in MATS) for i in range(4)]
        fs=[tuple(s*(5*(a[i][k]-a[j][k])-17*D4[k]) for k in range(81)) for i in range(4) for j in range(4) if i!=j]
    else:
        x,y,z=u;v=(-q*x-q*y+p*z+q*(tag==7),q*x-z,q*y-p*z,z)
        a=[tuple(sum(x*y for x,y in zip(row,v)) for row in A) for A in MATS]
        if tag==6:fs=[tuple(500*sum(A[i] for i in range(4) if mask[i])-183*q for A in a) for mask in it.product((0,1),repeat=4)]
        else:fs=[tuple(-A[i] for A in a) for i in range(4)]
    return fs
def req(w):
    t=w.n()
    e=inv=()
    if t in (0,2,4):
        e,inv=((lambda x: tuple((x>>(2*k))&3 for k in range(4)))(w.n()) for _ in range(2))
        ck(all(e[inv[i]]==inv[e[i]]==i for i in range(4)),'invalid permutation')
    u=()
    if t==3:
        u=(w.n(),);ck(u[0]<4,'column')
    if t>=4:
        ck(t<=7,'tag');u=tuple(w.z() for _ in range(3))
    return (t,e,inv,u)
def verify(data,links,p,q,s):
    d,w=Wire(data),Wire(links)
    n,nc,ng=d.n(),d.n(),d.n()
    B=tuple(tuple(d.z() for _ in range(81)) for _ in range(n))
    z=(0,)*81
    L=tuple(d.count(d.n) for _ in range(ng))
    pool=tuple((i,) for i in range(nc))+L
    ck(w.n()==len(pool),'witness entries')
    for allowed in pool:
        request=req(w)
        ll=w.count(lambda:(w.n(),w.n()))
        fs=vand(p,q,s,request)
        ck(len(ll)==len(fs),'witness option count')
        for (idx,factor),values in zip(ll,fs):
            if not factor:
                ck(max(values)<0,'strict request')
            else:
                ck(idx in allowed,'witness clause membership')
                row=B[idx] if idx<len(B) else z
                ck(all(a<=factor*b for a,b in zip(values,row)),'certificate row comparison')
    w.end()
    @lru_cache(maxsize=50000)
    def row(i,h):
        if not h:return B[i] if i<len(B) else z
        old=row(i,h[:-1])
        return tuple(old[j]+old[k] for j,k in enumerate(shift[h[-1]]))
    cnt=Counter()
    def node(path,h,depth):
        ck(depth<4096,'depth')
        t=d.n();cnt[t]+=1
        if t==0:
            terms=d.count(lambda:(d.n(),d.n()))
            ck(all(i in path for i,_ in terms),'stop row missing')
            vals=[(f,row(i,h)) for i,f in terms]
            ck(all(sum(f*r[j] for f,r in vals)<0 for j in range(81)),'stop is not negative')
        elif t==1:
            i,num=d.n(),d.n()
            ck(i<len(L) and num==len(L[i]),'wrong disjunction count')
            for r in L[i]:node(path|{r},h,depth+1)
        elif t==2:
            c,k=d.n(),d.n()
            ck(c<4 and k<3,'bad bisection')
            for r in (0,1):node(path,h+((c,k,r),),depth+1)
        else:raise ValueError('bad node tag')
    node(set(range(nc)),(),0);d.end()
    return n,len(pool),cnt
fname=sys.argv[1]
with open(fname,'rb') as f:ck(hashlib.file_digest(f,'sha256').hexdigest()=='fec7d4543c1722f4fb7de84ac1e3d660fc18c0915bb49e3a8a4ea45b3548de5b','ZIP hash')
with zipfile.ZipFile(fname) as z:
    for p,q in ((1,2),(1,3),(1,4),(2,5)):
        for s,suff in ((-1,'N'),(1,'P')):
            tag=f'D{p}{q}{suff}'
            if len(sys.argv)>2 and tag not in sys.argv[2:]:continue
            st=z.read('Geo4/Compiled/'+tag+'.lean').decode()
            finds=[re.search(fr'^def {key}{tag} := "([^"]+)"',st,re.M).group(1) for key in ('data','links')]
            ck(all(256<=ord(c)<=511 for a in finds for c in a),'Unicode payload range')
            raw_data, raw_links=(bytes(ord(c)-256 for c in a) for a in finds)
            result=verify(raw_data,raw_links,p,q,s)
            if tag=='D14P':
                for altered in (raw_data[:-1],raw_data+b'\0'):
                    try: verify(altered,raw_links,p,q,s)
                    except (ValueError,IndexError): pass
                    else: raise ValueError('negative control unexpectedly passed')
                print('D14P rejected both truncated and trailing-byte controls')
            print(tag, 'PASS', result, flush=True)
