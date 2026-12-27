from math import log

def lower(m):
    d=0
    while 5**d<2**m:d+=1
    return d

def upper(m):
    b,r=divmod(m,9)
    return 4*b+(r+1)//2
for k in range(1,31):
    a,b=k+lower(k-1),k+upper(k-1)
    assert a<=b
    if k<=16:assert a==b
    if k==17:assert (a,b)==(24,25)
    print(k,a,b)
assert 5**3<2**9<=5**4
old_lo=log(9,5); new_lo=1+log(2,5); new_hi=13/9
print('rate interval',new_lo,new_hi,'gap reduction',1-(new_hi-new_lo)/(1.5-old_lo))
