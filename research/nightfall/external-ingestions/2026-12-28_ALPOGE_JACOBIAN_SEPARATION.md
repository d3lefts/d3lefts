# Alpöge–Fable Keller map: exact separation cost of global recovery
28 December 2026 — NIGHTFALL external intake and independent mathematical transfer.

## Provenance and scope
User supplied two Wolfram|Alpha queries: differentiation/determinant of the explicit map and evaluation at (0,0,-1/4). The JavaScript-only pages expose their exact input strings, not independently inspectable result pods. We re-evaluated using exact symbolic algebra. This is the counterexample announced by Levent Alpöge in July 2026, crediting Akhil Mathew and Claude Fable 5, explained by [Terence Tao, 21 July](https://terrytao.wordpress.com/2026/07/21/a-digestion-of-the-jacobian-conjecture-counterexample/), with known cubic-root incidence structure. It is not a new NIGHTFALL counterexample. The two-dimensional conjecture is not resolved by it.

Other direct antecedents:
* [alerad/alpoge-lean](https://github.com/alerad/alpoge-lean) reports formalization of the cubic incidence equivalence, finite fiber sizes, and missed curve. No independent Lean replay in this intake.
* [shadybrook/jacobian-counterexample-audit, Five Directions §2](https://github.com/shadybrook/jacobian-counterexample-audit/blob/main/FIVE_DIRECTIONS.md) establishes the unit group of the ordered collision space. We credit this direct structural precedent. The elementary argument below rederives just the required invariant-unit fact and applies it to global polynomial separation. Targeted searches found the unit-group result, not the stated determination-cost theorem; no exhaustive priority claim is made.
* [Gao, Counterexamples in dimensions greater than two](https://arxiv.org/abs/2608.00222) develops the tangent-sweep mechanism. The same-source July counterexample is distinct from the December Alpöge arithmetic corpus already archived in 2026-12-14_ALPOGE_CORPUS.md.

## 1. Exact source audit and fiber model
Let f=(a,b,c) with
    a=(1+xy)^3 z+y^2(1+xy)(4+3xy),
    b=y+3x(1+xy)^2 z+3xy^2(4+3xy),
    c=2x-3x^2y-x^3z.
An exact symbolic expansion gives det Df=-2, and the three different points
    (0,0,-1/4), (1,-3/2,13/2), (-1,3/2,13/2)
map to (-1/4,0,0).

Over any field of characteristic not two, define the normalized projective cubic
    C(T,U)=cT^3-2T^2 U+bTU^2-2aU^3.
A source point (x,y,z) has the projective root [T:U]=[1+xy:x]. When x≠0, t=y+1/x obeys
    P(t)=ct^3-2t^2+bt-2a=0, P'(t)=2/x.
Conversely for each simple finite root t the unique source is
    x=2/P'(t), y=t-P'(t)/2, z=(2x-3x^2y-c)/x^3.
The inverse expressions recover the full target by symbolically reducing their numerators modulo P(t); the only required denominators are nonzero for a simple root. At infinity the root is simple iff c=0 (the T^2U coefficient is -2); the unique source is x=0, y=b, z=a-4b^2. Thus every fiber is in exact bijection with the simple projective roots of its normalized cubic. In particular there can be only 0, 1 or 3 rational points in a fiber (two simple rational roots force the third distinct rational root). These are prior structural facts, independently replayed here.

## 2. Exact fixed-polynomial versus adaptive scalar determination
**Theorem (characteristic zero, over an algebraically closed field):** For the above observation f, two additional scalar polynomial observations are necessary and sufficient to recover every source point. A single adaptive linear scalar observation selected from four fixed directions is sufficient after f has been observed. One projective-valued observation also suffices. In the fixed two-scalar case a polynomial decoder exists, not merely set-theoretic recovery.

### Lower bound: not even an arbitrarily high-degree polynomial can suffice
Suppose g(x,y,z) is a polynomial and (f,g) is injective, i.e. g separates every pair of points in every fiber. Restrict to targets whose cubic has three distinct finite roots r,s,t, with S=r+s+t nonzero. The exact coefficient parameters are
    c=2/S, b=2(rs+rt+st)/S, a=rst/S.
The three source points p_r,p_s,p_t are rational functions in the root variables by the inverse formula and, in particular,
    x_r=S/[(r-s)(r-t)], y_r=r-1/x_r,
and the analogous expressions for p_s,p_t. Their only possible poles on this finite-root chart are at S=0 or at a pairwise root collision.

The regular function h(r,s,t)=g(p_r)-g(p_s) is nowhere zero on the open set where S(r-s)(r-t)(s-t)≠0. Factor numerator and denominator in the unique factorization domain k[r,s,t]. By the Nullstellensatz, every irreducible numerator factor must be one of the four excluded linear factors: otherwise it has a zero in the open set, because its irreducible hypersurface cannot be covered by other distinct irreducible hypersurfaces. The denominator already has that property from reconstruction. Hence
    h=K (r-s)^A (r-t)^B (s-t)^C S^D,
with K≠0 and integers A,B,C,D (allowing poles on omitted hyperplanes).

Now take r to infinity while s,t remain generic fixed distinct finite roots. The target tends to (st,2(s+t),0); p_r tends to (0,2(s+t),st-16(s+t)^2), while p_s and p_t tend to the distinct finite-root inverse branches of that same target. For p_r, the limit of x is zero, and y tends to b; the first map component solves for z near infinity chart since 1+xy tends to one. For the other two, their derivatives remain nonzero. The explicit inverse formulas verify these finite limits algebraically. Since g separates the three limit points, h has a finite nonzero value at this generic boundary. Comparison of the powers of r gives A+B+D=0. Taking s and t to infinity in turn gives A+C+D=0 and B+C+D=0. Thus A=B=C and D=-2A.

Consequently h is a constant times an integral power of
    V=(r-s)(r-t)(s-t)/S^2.
This function V is invariant under the 3-cycle (r,s,t)->(s,t,r); it is the alternating Vandermonde divided by a symmetric square. So h is invariant under cycling as well. But by definition
    h(r,s,t)+h(s,t,r)+h(t,r,s)=0.
This forces 3h=0, contradicting h≠0 in characteristic zero. This proves the lower bound. It uses a direct elementary rederivation of the ordered-collision unit obstruction; it does NOT claim the underlying unit group is new. The cyclic argument is specific to the field characteristic not three; we make no corresponding scalar lower-bound claim in characteristic three.

### Upper bound: explicit two-coordinate polynomial recovery
Observe (x,y). If x≠0 then c gives z, and if x=0 then a gives z. More strongly, write U=1+xy. The identity (U-xy)^5=1 has every summand divisible by U^3 or x^3, so there are fixed polynomials A(x,y),B(x,y) with A U^3+B x^3=1:
    A=sum_(j=3)^5 binom(5,j) U^(j-3)(-xy)^(5-j),
    B=sum_(j=0)^2 binom(5,j) U^j(-1)^(5-j)x^(2-j)y^(5-j).
Then
    z=A[a-y^2 U(4+3xy)] + B[2x-3x^2y-c].
This is a universal polynomial decoder.

### Adaptive and projective upper bounds
A fiber contains at most three points. Their (x,y) values are distinct. For a pair of distinct planar points exactly one projective direction of linear forms fails to separate the pair; there are at most three pairs. Hence one of x, y, x+y, x+2y is injective on the fiber in any characteristic not two. After observing f, compute its finite fiber and choose a direction that separates that fiber. The subsequent scalar observation determines the original source. A nonadaptive scalar cannot suffice over the algebraically closed characteristic-zero field by the preceding theorem. There is no claim that evaluating the adaptive choice has zero computation cost. Alternatively, the one projective record [1+xy:x], which is defined everywhere, determines the source from f by the simple-root model. It uses a projective codomain instead of the affine scalar codomain; these cost models must not be conflated.

The distinction is an exact instance of NIGHTFALL's global collision criterion versus local Jacobian rank, scalar vs projective observation type, and fixed-vs-adaptive report budget. The polynomial two-coordinate decoder is stronger than purely set-theoretic factorization. Over a finite field a nonuniform polynomial obtained by interpolation on the finite source can label each fiber using one scalar; this does not contradict the algebraic-closure lower bound.

## 3. Closed finite-field fiber census
For any finite field F_q of odd characteristic, write kappa=1 if char≠3 and kappa=q if char=3. The number N_3 of targets with three rational source points is
    N_3=(q^3-q^2+2q-2 kappa)/6.
Proof: Count unordered triples of distinct points of P^1(F_q) whose binary cubic admits the specified normalized T^2U coefficient. With one infinity the other two finite roots can be any distinct pair, giving binom(q,2). With three finite roots the sum S must be nonzero. Among the q^2 ordered triples with sum zero, the union of any repeated-coordinate condition has size 3q-2 kappa by inclusion-exclusion; thus (q^2-3q+2 kappa)/6 unordered distinct triples are excluded. Adding the two cases gives the formula. By the fiber-size classification and total source and target cardinality q^3,
    N_1=q^3-3N_3, N_0=2N_3.
The exact number of ordered distinct collision pairs is 6 N_3. Counting the three-root classes therefore also supplies a precise finite-field obstruction/ambiguity ledger. This finite-field count is a direct consequence of the known root model; related statistics already appear in the cited collision-space literature, so we do not assert priority.

## 4. Verification status
Run independent_checks.py (SymPy plus exact integer modular enumeration). It tests the determinant, collisions, forward and inverse root identities, finite limits at infinity, exponent-relation system, prime and extension-field fiber counts, projective labels, and adaptive-direction separation. Exhaustive checks cover 21 odd-order fields, 1,119,969 source points and 182,794 three-point fibers. The explicit polynomial decoder identity also replays exactly. The symbolic checks and finite enumeration support the universal written argument, not an end-to-end Lean certification. Prior global source results are credited above. The polynomial separation theorem is proposed as a downstream NIGHTFALL transfer for the flagship and should undergo independent specialist review prior to a publication/priority claim.
