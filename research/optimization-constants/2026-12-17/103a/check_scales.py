from fractions import Fraction as Q
from itertools import product
m=67
delta=Q(2,m)
u=3-delta
b=2+u
B=1+b
Mpower=m*u
h=1+m*B
tau=m*B
q=2*h-Mpower-3
N=h+q
T=3*N-tau
assert (Mpower,h,tau,q,N,T)==(199,401,400,600,1001,2603)
assert 1+m*(1+b-2*u)==3
assert 2*h-q-Mpower==3
assert all(i-max(i,j)+j*(b-2*u)<=0 for i,j in product(range(3),repeat=2))
assert 1+2*h-q-2*Mpower==-195
assert h-tau-3==-2
gamma=Q(2603,2604)
old=Q(4,2615)
witness=4*gamma/(T+2*gamma)
endpoint=Q(4,T+2)
assert 0<gamma<1 and witness==Q(2,1303)
assert Q(4000000000000,2615000000000001)<old<witness<endpoint
assert Q(4,T+2) > Q(4,2615)
print('PASS: admissible',witness,'supremum',endpoint,'old endpoint',old)
