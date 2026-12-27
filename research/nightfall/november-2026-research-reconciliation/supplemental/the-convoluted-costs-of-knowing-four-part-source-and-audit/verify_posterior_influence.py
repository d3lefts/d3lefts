#!/usr/bin/env python3
"""Exact rational audit of a two-stage posterior-influence example.

Finite example only: not a proof of the arbitrary-product Q2 inequality.
"""
from fractions import Fraction as Q
from itertools import product

signs=(-1,1)
posterior={-1:Q(1,4),1:Q(3,4)}
xs=list(product(signs,repeat=2))
prob_x=Q(1,4)
f=lambda theta,x: Q(theta*x[0]*x[1])
m=lambda x: sum((p*f(theta,x) for theta,p in posterior.items()),Q(0))
# For unobserved coordinates use best squared-error Bayes predictor m(X) given observations.
def conditional_mean(observed_indices, x):
    matching=[y for y in xs if all(y[i]==x[i] for i in observed_indices)]
    return sum((m(y) for y in matching),Q(0))/len(matching)

def source_risk(indices):
    return sum((ptheta*prob_x*(f(theta,x)-conditional_mean(indices,x))**2
                for theta,ptheta in posterior.items() for x in xs),Q(0))

def posterior_floor():
    return sum((ptheta*prob_x*(f(theta,x)-m(x))**2
                for theta,ptheta in posterior.items() for x in xs),Q(0))

def residual_risk(indices):
    return sum((prob_x*(m(x)-conditional_mean(indices,x))**2 for x in xs),Q(0))

for indices in [(),(0,),(0,1)]:
    assert source_risk(indices)==posterior_floor()+residual_risk(indices)
assert posterior_floor()==Q(3,4)
assert [source_risk(indices) for indices in [(),(0,),(0,1)]]==[Q(1),Q(1),Q(3,4)]
assert [residual_risk(indices) for indices in [(),(0,),(0,1)]]==[Q(1,4),Q(1,4),Q(0)]

# Unbiased cross-posterior influence estimator U = 0.5 Delta(theta)*Delta(theta')
# On independently sampled coordinate replacement; both models independent given D.
def cross_influence(i):
    total=Q(0)
    for x in xs:
        for replacement in signs:
            y=list(x); y[i]=replacement; y=tuple(y)
            for a,pa in posterior.items():
                for b,pb in posterior.items():
                    u=Q(1,2)*(f(a,x)-f(a,y))*(f(b,x)-f(b,y))
                    total+=prob_x*Q(1,2)*pa*pb*u
    return total

def true_influence(i):
    return sum((prob_x*Q(1,2)*Q(1,2)*(m(x)-m(tuple(replacement if j==i else x[j] for j in range(2))))**2
                for x in xs for replacement in signs),Q(0))
for i in (0,1):
    assert cross_influence(i)==true_influence(i)==Q(1,4)

# For degree-two m=a_12 x1 x2, potential p=sum of coordinate influences.
# Conditioning on x1 produces a degree-one m_x1(x2), with potential 1/4.
p0=sum((true_influence(i) for i in (0,1)),Q(0))
p1=Q(1,4)
assert p0==Q(1,2) and p0-p1==true_influence(0)
print('EXACT_RATIONAL_CHECK_PASSED')
print('model_floor =',posterior_floor())
print('risk_by_state_reads =',[str(source_risk(z)) for z in [(),(0,),(0,1)]])
print('state_residual_risk =',[str(residual_risk(z)) for z in [(),(0,),(0,1)]])
print('cross_posterior_influence =',[str(cross_influence(i)) for i in (0,1)])
print('degree_weighted_potential_before_after_one_read =',p0,p1)
