# Quantitative extension and source checkpoint (2026-11-30)
Lean source: research/nightfall/formalization/csp/CornerQuadrilateral.lean, commit bed87385361f704812d1f51f197f56b384cdaaff.
Status: complete candidate algebraic proof source, not a kernel receipt. Geometric expansion and Gauss inputs remain explicit dependencies, not formalized continuum theorems. The new physical compatibility law remains open.
Exact inverse: on the trace-free coordinates (xx,yy,zz,xy,xz,yz,tx,ty,tz) the nine residual map has determinant 16384/3645. In the full ten-component frame, inverse absolute row sums are (9/4,21/20,21/20,21/20,5/4,5/4,5/4,3/2,3/2,3/2). Hence the sharp maximum-entry error amplification is 9/4. It is attained when the three axis residuals equal one and all other residuals equal zero.
Sharp local CAT(0) distance obstruction: for equal target sides s and diagonals d >= sqrt(2)s, the exact minimum uniform error over CAT(0) four-point assignments equals (d-sqrt(2)s)/(1+sqrt(2)). Lower: use quadrilateral inequality and error bounds (if e>=d the lower bound is immediate). Upper: Euclidean square with side s+e, diagonal sqrt(2)(s+e)=d-e. For a smooth positive-sectional-curvature tangent plane, normal-coordinate four-point sides are sqrt(2)r-Kr^3/(6sqrt(2))+O(r^4) and diagonals 2r. Compare to equal-side ideal configuration: perturbing the target distance vector by O(r^4) perturbs its distance to the CAT(0) set in sup norm by at most O(r^4) (triangle inequality and infimum). Consequently the earlier liminf is an exact limit K/[6(1+sqrt(2))] for K>0. This is a sharp local distortion coefficient, not an embedding of a neighborhood, and not a proof of emergent Einstein dynamics.
Internal exact audit executed with Python/SymPy, separate matrix inversion (not independent nonauthor review): determinant, both inverse products, all ten row sums, all 512 sign vertices checked; exact maximum 9/4. Reproduce the algebraic audit using the following code.
```python
import sympy as s
from itertools import product
R=s.Rational
a,b,c,d,e,f,g,h,i=s.symbols('a b c d e f g h i')
v=s.Matrix([a,b,c,d,e,f,g,h,i]); t=a+b+c
p=s.Matrix([t-R(5,3)*a,t-R(5,3)*b,t-R(5,3)*c,
 t-R(5,3)*(R(9,25)*a+R(16,25)*b+R(24,25)*d),
 t-R(5,3)*(R(9,25)*a+R(16,25)*c+R(24,25)*e),
 t-R(5,3)*(R(9,25)*b+R(16,25)*c+R(24,25)*f),
 -R(2,3)*g,-R(2,3)*h,-R(2,3)*i])
A=p.jacobian(v); B=A.inv()
full=(B[0,:]+B[1,:]+B[2,:]).col_join(B)
assert A*B==s.eye(9) and B*A==s.eye(9)
assert A.det()==R(16384,3645)
assert [sum(map(abs,full[j,:])) for j in range(10)]==[R(9,4)]+[R(21,20)]*3+[R(5,4)]*3+[R(3,2)]*3
assert max(max(map(abs,full*s.Matrix(x))) for x in product([-1,1],repeat=9))==R(9,4)
```
Independent review and scoped novelty search outstanding. Do not promote any new declaration until an actual named kernel/axiom audit succeeds. Existing compiler untouched; no manuscript certification inventory fabricated for this unreviewed component.
