# 50a: degree-two triangle positivity improves Quantum Max Cut
Devin Wright (NIGHTFALL), 16 December 2026. This proof uses the same rounding framework
and analytic correlation lemmas as the current Tao entry:
**C_50a >= 194491/312500 = 0.6223712**, improving the listed 0.621578
by 0.0007932. There is no change of SDP level or circuit depth.

The key is not just retuning: the level-2 SDP already has enough positivity
to prevent simultaneous interference on the entire active-edge region.

## The triangle inequality

```text
For vertices i,j,k put T_ab = X_a X_b + Y_a Y_b + Z_a Z_b, and
D = 3 I + T_ij + T_ik + T_jk. From T_ab^2 = 3 I - 2 T_ab and
the anticommutator of adjacent T terms being twice the opposite T term,
D^2 = 6 D. A full level-2 quantum Lasserre moment functional is
nonnegative on D^*D since D has degree two. Its normalized pair
correlations s_ab = E_sdp[T_ab]/3 therefore obey
s_ij + s_ik + s_jk >= -1. We use the usual symmetrized full level-2
solution, not a relaxation restricted to star inequalities.
This calculation is checked independently in the Pauli algebra.

For x=-s_ij and z_ab=max(0,(-1-3s_ab)/2), if both adjacent weights are
positive then z_ik+z_jk <= (1-3x)/2. In particular if x>=1/3 there is no
positive-angle common neighbor for this edge, even on graphs with many
triangles. In that region the YY interference term vanishes identically.

```

## The residual interference bound

```text
For 0<=x<1/3 use the original exponential cosine law.
Write P=C_{i\j} C_{j\i}, t_k=tan(2 theta_ik)tan(2 theta_jk),
S=sum t_k, and u=min(1/5,exp(lambda*(1-3x)/2)-1).
Every t_k is nonnegative and <=u by
sqrt((exp(2lambda z1)-1)(exp(2lambda z2)-1))
<=exp(lambda(z1+z2))-1 (AM–GM). Cauchy–Schwarz and the star budget
give S<=exp(2lambda(1-z_ij))-1<=1/5, using superadditivity of
t -> exp(2lambda t)-1 on nonnegative t. The angle restriction is
checked with outward rational rounding.

The two product formulas in Eriksson then have A=P prod(1+t_k) and
B=P prod(1-t_k), with ZZ=(A+B)/2 and YY=(A-B)/2. For the nonnegative
ZZ coefficient a and lower-bounded YY coefficient b:
- ZZ/P >= 1 + max(0,S(S-u))/2, by the degree-two elementary symmetric sum.
- YY/P <= sinh(S) <= (150/149)S, by bounding each elementary symmetric
  sum by S^j/j! and using S<=1/5.
- Therefore a*ZZ+b*YY >= P times the minimum, over S in [0,1/5], of
  a + a*max(0,S(S-u))/2 - (150/149)*max(0,-b)*S.
  This linear/quadratic minimum is computed exactly.
- Independently, for d=max(0,-b)<=a, AM–GM gives the simpler
  a*ZZ+b*YY >= P sqrt((a^2-d^2)*(1-u/5)), since
  prod(1-t_k^2)>=1-sum(t_k^2)>=1-u/5.
- Take the larger of these bounds and the original lower bound.
  The original positive-s-region check is unchanged.

```

For the sinh estimate, the first nonconstant term of sinh(S)/S is at most 1/150. Every subsequent term is at most 1/500 of its predecessor. Thus the sum is at most 1 + (1/150)/(1-1/500) < 150/149, with the continuous interpretation at zero. When the lower bound for the bracket multiplying P is negative, the verifier uses P ≤ 1. Otherwise it uses the exponential lower bound for P.

Retuned rational parameters are kappa=0.81629006,
frame (36458076,54259307,65370205), lambda=0.073752.
The zero-float verifier checks 17,676 gap-free cells with 32 Hermite
degrees. An alternate 192-bit Arb tiling using only AM–GM there also
passes. Both use the same inherited Mehler–Hermite coefficient verifier;
they are independent interval checks, not independent algorithm proofs
or third-party review.

Run `bash replay.sh` (downloads the single pinned source), or
`bash replay.sh /path/to/certify_c50a.py` offline.
Set ARB_RECHECK=1 with python-flint installed for the optional second route.
The first route is standard-library only.

Sources: [Tao 50a](https://teorth.github.io/optimizationproblems/constants/50a.html);
[Eriksson, Lemma 4.1 and Theorem 3.1](https://airr.science/papers/ARR-2026-3WBG0NNYEG9FT9TJ/);
[Tiruviluamala's pinned exact verifier](https://github.com/theslyprofessor/quantum-maxcut-c50a/tree/5809df6c71a587a599390cc5c8bd9352fe9ae8ad).
The overlay verifies the pinned source SHA and does not redistribute it.
NIGHTFALL used AI assistance for the proof, parameter search, code, verification and submission. Devin Wright personally reviewed the claim, references and supporting information. Independent replay is welcome.
