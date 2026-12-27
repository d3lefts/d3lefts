"""Exact dynamic ANOVA observer for quadratic tables on independent finite blocks.

The block probabilities are supplied and already normalized. This code does not
authenticate the factor tables, prove a claimed global bound on |f|, or prove
an influence inequality. Exact rational arithmetic; Python 3.11+.
"""
from fractions import Fraction as F


def dot(prob, values):
    return sum((p*v for p,v in zip(prob, values)), F(0))


class QuadraticObserver:
    def __init__(self, prob, unary, pair, constant=F(0)):
        self.prob = [tuple(map(F, p)) for p in prob]
        self.m = len(prob)
        assert len(unary) == self.m
        assert all(sum(p,F(0)) == 1 and all(x>=0 for x in p) for p in self.prob)
        self.unary = [tuple(map(F, t)) for t in unary]
        assert all(len(self.unary[i]) == len(self.prob[i]) for i in range(self.m))
        self.pair = {tuple(key): tuple(tuple(map(F,row)) for row in values)
                     for key,values in pair.items()}
        for (a,b), matrix in self.pair.items():
            assert 0<=a<b<self.m and len(matrix) == len(prob[a])
            assert all(len(row)==len(prob[b]) for row in matrix)
        self.active=set(range(self.m))
        self.observed={}
        self.mean=F(constant)
        self.h=[list(t) for t in self.unary]
        for b in range(self.m):
            mb=dot(self.prob[b],self.h[b])
            self.mean+=mb
            self.h[b]=[v-mb for v in self.h[b]]
        self.static={}
        self.pair_energy={}
        self.pair_sums=[F(0)]*self.m
        for a in range(self.m):
            for b in range(a+1,self.m):
                if (a,b) in self.pair:
                    T=self.pair[a,b]
                else:
                    T=tuple(tuple(F(0) for _ in prob[b]) for _ in prob[a])
                ma=[dot(self.prob[b],row) for row in T]
                mb=[dot(self.prob[a],[T[ia][ib] for ia in range(len(T))])
                    for ib in range(len(prob[b]))]
                m_ab=dot(self.prob[a],ma)
                self.static[a,b]={'ma':ma,'mb':mb,'mean':m_ab}
                self.mean+=m_ab
                for ia in range(len(prob[a])):
                    self.h[a][ia]+=ma[ia]-m_ab
                for ib in range(len(prob[b])):
                    self.h[b][ib]+=mb[ib]-m_ab
                E=sum((self.prob[a][ia]*self.prob[b][ib]*
                        (T[ia][ib]-ma[ia]-mb[ib]+m_ab)**2
                      for ia in range(len(prob[a]))
                      for ib in range(len(prob[b]))),F(0))
                self.pair_energy[a,b]=E
                self.pair_sums[a]+=E
                self.pair_sums[b]+=E
        self._check_centering()

    def _check_centering(self):
        assert all(dot(self.prob[b],self.h[b])==0 for b in self.active)

    def norm_unary(self,b):
        return dot(self.prob[b],[v*v for v in self.h[b]])

    def influence(self,b):
        assert b in self.active
        return self.norm_unary(b)+self.pair_sums[b]

    def potential(self):
        return sum((self.influence(b) for b in self.active),F(0))

    def risk(self):
        return sum((self.norm_unary(b) for b in self.active),F(0))+sum(
            (e for (a,b),e in self.pair_energy.items()
             if a in self.active and b in self.active), F(0))

    def select(self):
        return max(sorted(self.active),key=lambda b:self.influence(b)) if self.active else None

    def read(self,a,value):
        assert a in self.active and 0<=value<len(self.prob[a])
        assert self.prob[a][value]>0, 'observed state impossible under declared law'
        self.mean+=self.h[a][value]
        self.active.remove(a)
        self.observed[a]=value
        for b in sorted(self.active):
            x,y=(a,b) if a<b else (b,a)
            T=self.pair.get((x,y))
            s=self.static[x,y]
            # Slice vector in b, conditional on value of a.
            if T is None:
                raw=[F(0)]*len(self.prob[b])
            elif a<b:
                raw=list(T[value])
            else:
                raw=[T[j][value] for j in range(len(self.prob[b]))]
            if a<b:
                marginal=s['mb']
            else:
                marginal=s['ma']
            avg=dot(self.prob[b],raw)
            delta=[raw[j]-avg-(marginal[j]-s['mean'])
                   for j in range(len(raw))]
            self.h[b]=[old+inc for old,inc in zip(self.h[b],delta)]
            self.pair_sums[b]-=self.pair_energy[x,y]
        self._check_centering()
        return self.mean
