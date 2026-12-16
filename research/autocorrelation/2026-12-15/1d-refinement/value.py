"""Exact C_1d value 2N max|c| / S^2 from a checker's output (stdlib only), and direct re-sum of the
deciding lag from the witness file."""
import sys, re, struct
from fractions import Fraction as F
t=open(sys.argv[1]).read()
N=int(re.search(r'^N (\d+)',t,re.M).group(1)); S=int(re.search(r'^S (-?\d+)',t,re.M).group(1))
m=int(re.search(r'max_abs_c (\d+)',t).group(1)); k=int(re.search(r'argmax (\d+)',t).group(1))
v=F(2*N*m,S*S); print('value',v.numerator,'/',v.denominator)
d=v.numerator*10**30//v.denominator; print('decimal',str(d)[0]+'.'+str(d)[1:])
if len(sys.argv)>2:
    import array; a=array.array('q'); a.frombytes(open(sys.argv[2],'rb').read()); assert len(a)==N
    lo=max(0,k-N+1); hi=min(k,N-1); s=sum(a[i]*a[k-i] for i in range(lo,hi+1))
    print('direct re-sum at lag',k,'=',s,'abs matches' if abs(s)==m else 'MISMATCH', 'S matches' if sum(a)==S else 'S MISMATCH')
