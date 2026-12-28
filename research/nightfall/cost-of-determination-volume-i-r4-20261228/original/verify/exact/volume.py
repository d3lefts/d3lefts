"""Connect recomputed logs to the numerical claims printed in Section 3."""
from math import comb
from pathlib import Path
from fractions import Fraction
from re import findall, search

here = Path(__file__).resolve().parent
paper = here.parent.parent / 'paper'

def numbers(path):
    return path.read_text().replace('{,}','').replace(',','')

tex = numbers(paper/'transition.tex')
table = tex.split('The exact switch on 32 labels')[1].split(r'\bottomrule')[0]
earlier = tex.split('A switch at 32 labels')[1].split(r'\bottomrule')[0]
def rows(s):
    return [[int(x) for x in findall(r'\d+',line)] for line in s.splitlines()
            if line.strip()[0:1].isdigit() and '&' in line]
assert len(rows(table))==len(rows(earlier))==2
first = (here/'overlaps.log').read_text().split('p=')[1:]
second = (here/'equality.log').read_text().splitlines()
direct = (here/'construction.log').read_text().splitlines()[::2]
old = (here/'layers.log').read_text().splitlines()[-2:]
# Compare the companion table with the exact witness counts as well.
ledger = numbers(paper.parent/'RESEARCH.md').split('| Higher demand | Critical layer |',1)[1]
summary = [line.strip('|').split('|') for line in ledger.split('\n\n',1)[0].splitlines()[2:] if line.startswith('| ')]
for row,prior,A,B,L,V,entry in zip(rows(table),rows(earlier),first,second,direct,old,summary,strict=True):
    p,a,c,cp,h,m,r = row
    misses = sum(map(int, findall(r'\d+',search(r'private counts \[(.*?)\]',L).group(1))))
    assert comb(32,a)-misses==h-m==int(search(r'complements (\d+)',L).group(1))
    assert [int(entry[i]) for i in (0,1,3,4,5)]==[p,a,misses,h-m,r], (p,misses,entry)

    assert c==a+1 and cp==a+p and r*m==h and m==1+(a+p-1)//p
    assert [p,a,cp,c]==list(map(int,search(r'p (\d+) a (\d+) choices \d+ Cp (\d+) C1 (\d+)',L).groups()))
    assert [h,m,r]==list(map(int,search(r'H1 (\d+) Hp (\d+) ratio (\d+)',L).groups()))
    assert A.startswith(f'{p} a={a} m={m} patterns={comb(31+2**m,2**m-1)} ')
    assert f'best upper numerator {h} ratio {h}/{m}' in A
    num=sum(comb(12-2*t,2) for t in range(6)) if p==13 else 1
    assert f'maximizing patterns={num}\n' in A
    assert B.startswith(f'p={p} ordered cover types={num} ')
    assert f'labelled choices={num*2**32} ' in B
    cap=max(Fraction(comb(32,min(16,32-p,j*p)),j+1) for j in range(33) if j+1!=m)
    lower=Fraction(comb(32,a),m)-comb(32-p,a)
    assert prior==[p-1,a,lower,cap,m] and cap<lower<r
    prev=Fraction(search(r' ratio=(\S+)',V).group(1))
    assert lower<=prev<r and '$'+str(prev)+'$' in tex
    for name in ('front','closing'):
        assert str(r) in numbers(paper/(name+'.tex'))
    print(f'p={p} table, upper bound, witness, cover types, abstract and transfer all agree')

