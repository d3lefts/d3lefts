from functools import lru_cache
C=[0,1]
for n in range(2,257):
    C.append(min(max(4*C[a],10*C[n-a]) for a in range(1,n)))
# Independent capacity formulation, using integer division and the fact
# that a binary split requires at least a 10-fold budget.
@lru_cache(None)
def cap(B):
    if B < 1: return 0
    if B < 10: return 1
    return cap(B//4)+cap(B//10)
for n in range(1,257):
    assert cap(C[n])>=n and cap(C[n]-1)<n
print('PASS: exact binary-tree minimax and independent capacity inverse agree for 256 factors.')
for n in (3,8,16,32,64,256):
    print(n,C[n],10**(n-1).bit_length(),70**(n-1).bit_length())
