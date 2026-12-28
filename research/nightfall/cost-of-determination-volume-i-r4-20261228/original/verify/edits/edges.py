"""Concrete lower-side checks with zeros, both signs, and irregular gaps."""
from input.planes import audit
for X in [(-3,-2,-1,1,2,3),(-2,-1,0,1,2,3),tuple(range(6)),(-31,-3,-1,2,7,19)]:
    for d in (5,6):
        audit(3,X,d)
for X in [tuple(range(-4,5)),tuple(range(9)),(-31,-3,-1,2,7,19,20,23,30)]:
    audit(4,X,4)
