import mpmath as mp
mp.mp.dps=50
t=mp.mpf('0.355895445446440269777926088844386874')
c=(1-t**2)/(1+t**2); s=2*t/(1+t**2)
M=40
# f = N/D, N=1+i s (z+w) - z w, D = 1 - c(z+w) + z w ; series in z,w
Nc={(0,0):mp.mpc(1),(1,0):1j*s,(0,1):1j*s,(1,1):mp.mpc(-1)}
Dc={(0,0):1,(1,0):-c,(0,1):-c,(1,1):1}
F={}
for n in range(M+1):
    for a in range(n+1):
        b=n-a
        v=Nc.get((a,b),0)
        for (p,q),dv in Dc.items():
            if (p,q)!=(0,0) and a-p>=0 and b-q>=0: v-=dv*F[(a-p,b-q)]
        F[(a,b)]=v
a0=F[(0,0)]; print('f0',a0, abs(a0))
def l1(n): return sum(abs(F[(a,n-a)]) for a in range(n+1))
ub=mp.mpf('0.302825279490987594821834194063173855726')
print('sum at ub', abs(a0)+sum(l1(n)*ub**n for n in range(1,M+1)))
# H normalization: H=(1-g)/(1-|a0|) with g = phase-rotated f so g(0)=|a0|; |h| = |f_alpha|/(1-|a0|)
A=abs(a0)
def h1(n): return l1(n)
for n in range(1,21): print(n, mp.nstr(h1(n),8), mp.nstr(2*mp.sqrt(n),6), mp.nstr(h1(n)*ub**n,6))
def tail(K,r): return sum(2*mp.sqrt(n)*r**n for n in range(K+1,400))
for K in (10,12,14,16,18):
    g=lambda r: sum(h1(n)*r**n for n in range(1,K+1))+tail(K,r)-1
    r=mp.findroot(g,ub-mp.mpf('1e-7'))
    print('K',K,'ceiling r (extremal truncated + Newman tail):',mp.nstr(r,15),' ub-r',mp.nstr(ub-r,4))
