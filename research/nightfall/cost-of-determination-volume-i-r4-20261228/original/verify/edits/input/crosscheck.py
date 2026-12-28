"""Cross-check saved exact calculations, including a deliberately wrong loss."""
import ast
from pathlib import Path

def reconcile(reduced):
    total=0
    for line in Path('planes.log').read_text().splitlines():
        a,b=line.split('(',1)
        p,d,n=map(int,a.split())
        if d!=4:continue
        X,counts=b.split(')')
        start=int(X.split(',')[0])
        _,m,c,D,l=map(int,counts.split())
        assert D-(c-m)==l
        if reduced[p,n,start]!=l:return False
        total+=1
    assert total==6
    return True

if __name__=='__main__':
    R={}
    for line in Path('diagonals.log').read_text().splitlines():
        p,n,t,_,m,c,d,P=line.split(maxsplit=7)
        i=(int(p),int(n),int(t))
        R[i]=int(d)
        assert int(c)-int(m)==R[i]
        if i in [(5,12,1),(6,14,1)]:
            assert R[i]==2 and ast.literal_eval(P)[0]==(0,1,2,3)
    assert reconcile(R)
    M=R.copy()
    M[6,14,1]=0
    assert not reconcile(M)
    print('PASS six rank comparisons and rejection of a false full-rank claim')
