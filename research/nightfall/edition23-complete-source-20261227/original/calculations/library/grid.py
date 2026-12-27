"""Edition 21. Generate exact cost tables using tiers, plus Cartesian frontiers."""
from math import comb, prod
from itertools import accumulate, product
from fractions import Fraction as F
from pathlib import Path
import csv
if not __debug__: raise RuntimeError('Assertions required')
def tiers(k):
    for j in range(k+1):
        yield comb(k,j)*8**(k-j)*14**j,3**(k+j)
def cost(k,q):
    if not 1<=q<=22**k: return None
    total=0
    for size,price in tiers(k):
        count=min(size,q)
        total+=count*price
        q-=count
    assert q==0
    return total

def front(k):
    """Maximal attainable capacities and minimal costs of Cartesian menus."""
    f={1:1}
    for _ in range(k):
        new={}
        for c,p in f.items():
            for r in range(1,23):
                new[c*r]=min(new.get(c*r,150**k+1),p*max(3*r,9*r-48))
        f={}
        best=150**k+1
        for c in sorted(new,reverse=True):
            if new[c]<best:
                f[c]=best=new[c]
    return sorted(f.items())

def peak(k):
    # At fixed Cartesian price, the ratio is largest at the first demand.
    q=1
    best=(F(0),0)
    for upto,p in front(k):
        best=max(best,(F(p,cost(k,q)),q))
        q=upto+1
    assert q==22**k+1
    return best
def out(path):
    path.mkdir(exist_ok=True)
    with (path/'paired_prices.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['q','free_menu','cartesian_menu','excess','factor_a','factor_b'])
        for q in range(1,485):
            m=cost(2,q)
            p,a,b=min((cost(1,a)*cost(1,b),a,b) for a,b in product(range(1,23),repeat=2) if a*b>=q)
            w.writerow([q,m,p,p-m,a,b])
    with (path/'tiers.csv').open('w',newline='') as f,(path/'peaks.csv').open('w',newline='') as h:
        w,v=csv.writer(f),csv.writer(h)
        w.writerow(['k','j','q_min','q_max','cost_increment','cost_at_q_max'])
        v.writerow(['grids','one_peak_q','unrestricted','cartesian','peak_ratio'])
        for k in range(1,13):
            q=0
            for j,(b,p) in enumerate(tiers(k)):
                w.writerow([k,j,q+1,q+b,p,cost(k,q+b)])
                q+=b
            assert q==22**k and cost(k,q)==150**k
            r,q=peak(k)
            c=cost(k,q)
            v.writerow([k,q,c,int(c*r),str(r)])
            if k<=5: print('grids',k,'peak demand',q,'ratio',r)
if __name__=='__main__': out(Path(__file__).parent/'tables')
