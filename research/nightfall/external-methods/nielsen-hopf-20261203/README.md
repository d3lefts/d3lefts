# Hopf spectral audit and integral holonomy extraction — 2026-12-03 v1

Status: attributed external intake and author-side mathematical synthesis. Exact finite checks below; no independent reviewer, Lean replay, global novelty clearance, or physical unification claim. Do not modify locked flagship manuscripts or receipt counts. Research lead: Devin J. Wright; AI-assisted derivation.

## Source and corrected mechanisms

Jennifer Lorraine Nielsen, *The Complex Hopf Fibration as the Canonical Space for Gauge–Gravity Unification*, [PhilPapers](https://philpapers.org/rec/NIETTU), [preprint v5, 2026-07-17](https://www.preprints.org/manuscript/202604.0315/v5). Accessible HTML checked; later PhilArchive revision not recovered or byte-matched. Retain classical Hopf quotient, holonomy, character-sector projections, Chern obstruction, and spectral gaps, not particle mass predictions.

- Section 4.11 Eq. (55): its proposed eigenlevel filter for L(p,1) is not the coexact Hodge spectrum. The standard Hopf contact form alpha on the unit round S^3 is fiber-invariant and curl alpha = +/-2 alpha, so Delta_1 alpha = 4 alpha descends to every L(p,1). Equation (55) excludes this eigenvalue for p>=2. For a finite isometric group action commuting with the operator, the descended eigenspace multiplicity is tr(P_G|E_lambda), P_G=|G|^{-1} sum_g rho(g). This counterexample concerns the coexact spectrum, not an independently specified horizontal-only operator. Coexact does not imply horizontal. See Christian Bär, [The curl operator on odd-dimensional manifolds](https://arxiv.org/abs/1702.02044), 2019, Theorems 5.2, 5.5.
- Eq. (150), tridiagonal mass matrix: the manuscript attributes weights +/-1 to d alpha. For a principal U(1) connection, R_t^* alpha=alpha, and pullback commutes with d, hence R_t^* d alpha=d alpha and R_t^*(alpha wedge d alpha)=alpha wedge d alpha. Any operator constructed equivariantly from these tensors and invariant metric preserves every weight sector. For a weight-s operator B, rho(t) B rho(t)^{-1}=exp(ist) B implies P_m B P_n=0 unless m=n+s. Here s=0, not +/-1. An additional non-invariant coupling would require separate justification. This is an exact obstruction to the stated torsion-mediated adjacent-sector argument.
- A first Chern number of one does not itself restrict Fourier weights to a finite list; existence of pullback classifying maps does not force uniqueness of a classifying space without the representing-property hypotheses.

Attribution: Nielsen motivates the intake; the corrected tools are established differential geometry and representation theory. The phase-invariant reconstruction baseline is Chien–Waldron [2016](https://doi.org/10.1137/15M1042140), [preprint](https://arxiv.org/abs/1312.5393). For affine decision-tree fibers see [Direct Sums for Parity Decision Trees, CCC 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/html/LIPIcs.CCC.2025.16/LIPIcs.CCC.2025.16.html). The six-vertex RP2 face list is classical; [source](https://www.maths.tcd.ie/~hmigca-18/slides/SoniaCGA.pdf). Search 2026-12-03 was targeted, not exhaustive.

## Research contract

Objective: extend the finite binary observable-span checkpoint [FLAGSHIP_UNIFICATION_20261202](../../FLAGSHIP_UNIFICATION_20261202.md) to exact compact/finite abelian phase observations, separating local rank from global identifiability and quantitative extraction. Feasible set: labeled rays with known graph, fixed small positive edge moduli, arbitrary phases modulo independent vertex gauge, ambient dimension at least vertex count. Exact oracle returns a chosen normalized cycle product; no charge for computation; finite phase alphabets have uniform prior. Existing baseline: full frame-graph integral cycle determination, and flagship binary code character invisibility; gap: discrete torsion not captured by real rank. Novelty threshold: substantive nonredundant resource theorem after corpus/prior-art comparison; significance threshold: unbounded gap or a useful quantitative recovery certificate. Cheapest test: six-vertex triangulation, compare integer Smith form with direct modular face evaluation. Audit plan: non-author checks independently derive integer normal form, enumerate phase fibers, verify gauge inequivalence, attack finite/continuous and restricted-oracle scope. Stop after this finite example and general algebraic proof; no publication or certification promotion.

## Integral phase-extraction proposition (author-side)

Let Gamma be a finite simple graph, c connected components, b=|E|-|V|+c. Fix a spanning forest and gauge its edges to phase 1. Each chord phase is independent, giving U(1)^b. For a finite q-phase alphabet, x in (Z/q)^b parametrizes phase assignments. A selected collection of oriented cycles defines integer matrix A with chord-coordinate rows; exact cycle phases are Ax mod q (or Ax mod 1 on the continuous torus). These are feasible normalized ray Gram matrices: choose fixed edge moduli r>0 with r*maximum_degree<1, diagonal 1, zero off graph, conjugate symmetric edge phases. Strict diagonal dominance proves positive definiteness uniformly in phase. Distinct gauge-fixed chord assignments are projectively inequivalent as labeled frames because their fundamental cycle products differ.

Let rank_Q A=s and d_1,...,d_s positive Smith factors. Integer unimodular row/column operations are automorphisms of both the torus and (Z/q) modules. Thus the continuous fiber is a translate of U(1)^(b-s) x product_i Z/d_i. Finite q fiber size is
    N_q(A)=q^(b-s) product_i gcd(q,d_i).
For uniform X, H(X|AX)=log2 N_q(A), I(X;AX)=b log2 q-log2 N_q(A), and optimal exact reconstruction probability=1/N_q(A). Conditional expectation is the average over the posterior coset; for a character chi it is chi(x) if chi annihilates ker A, zero otherwise. The optimal complex squared-error risk for an invisible unit character is 1, vs 0 for an observable character. These are exact noiseless finite-oracle statements, not sample complexity claims.

For full rank s=b, real linearization is injective yet d_i>1 gives residual discrete ambiguity on the torus. With finite q, a full-rank observation is complete exactly when all gcd(q,d_i)=1. Equivalently, the continuous obstruction is Hom(Z^b/row_Z(A), U(1)); when rows are face boundaries it is Hom(H_1(K;Z), U(1)). The distinction is integral saturation, not rank alone.

Adaptive extension: for a fixed deterministic depth-t exact character-query policy and a uniform finite abelian prior, each nonempty transcript fiber is the coset of the common kernel of its queried characters. This follows by induction: satisfying all path answers forces the same path. Full-state optimal posterior success is 1/|K_path|, so any policy has average success at most max_{|S|<=t} 1/|K_S|, attained by the best fixed subset. Randomized policies obey the same bound by conditioning on their independent randomness. For a homomorphic target T, posterior target is uniform on T(x)+T(K_path), and the same argument gives best success max_{|S|<=t} 1/|T(K_S)|. No adaptivity advantage for these tasks and fixed-depth exact queries under uniform prior; nonuniform priors, noise, nonlinear targets, expected rather than worst-case budgets, or changing menus are outside scope.

## Exact example: full rank but one hidden bit per block

Take K6 and measure only the ten triangle phases:
123 124 135 146 156 236 245 256 345 346.
All pair magnitudes fixed r=1/6; row off-diagonal sum 5/6, so lambda_min >=1/6. Star-tree at vertex 1; chord order 23,24,25,26,34,35,36,45,46,56. Integer determinant -2, Smith factors 1 nine times and 2 once. Direct constraints set 23,24,35,46,56 to 0; remaining five chords 25,26,34,36,45 all equal t with 2t=0. Thus measured triangle holonomies agree for zero and a nonzero sign twist. The unmeasured triangle 125 detects the twist. This is partial triangle access, not a counterexample to reconstruction from ALL triples in GBC or Chien–Waldron.

For m copies glued only at a single common vertex, the cycle lattice and measured rows decompose as a direct sum. Choose r=1/(5m+1) for a uniform positive spectral lower bound 1/(5m+1). Alternatively disjoint copies give a size-independent lower bound 1/6. Full real rank 10m; for even q, residual entropy m bits, reconstruction probability 2^(-m); odd q, no ambiguity. With continuous phases exactly 2^m possibilities per attainable transcript. At least m extra binary-valued measurements needed on the residual sign group; m unmeasured triangles 125, one per block, suffice. On that residual group even a general cycle character has at most two outcomes. This realizes an unbounded separation between full real rank and exact global extraction, with a uniformly well-conditioned Gram realization in the disjoint case.

Exact author-side check executed 2026-12-03 in Python with SymPy integer determinant/Smith normal form and separately direct face evaluation across q^10 assignments for q=2,3,4. Outputs:
    det=-2; Smith=(1,1,1,1,1,1,1,1,1,2)
    q=2: zero, (0,0,1,1,1,0,1,1,0,0)
    q=3: zero only
    q=4: zero, (0,0,2,2,2,0,2,2,0,0)
Replay (Python 3, SymPy):
```python
from itertools import combinations, product
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
E=list(combinations(range(2,7),2))
F=[tuple(map(int,s)) for s in '123 124 135 146 156 236 245 256 345 346'.split()]
A=Matrix([[int(e in [(a,b),(b,c)])-int(e==(a,c)) for e in E] for a,b,c in F])
assert A.det()==-2
assert list(smith_normal_form(A,domain=ZZ).diagonal())==[1]*9+[2]
for q in (2,3,4):
    sol=[]
    for x in product(range(q),repeat=len(E)):
        z=dict(zip(E,x))
        if all((z.get((a,b),0)+z.get((b,c),0)-z.get((a,c),0))%q==0 for a,b,c in F):
            sol.append(x)
    expected=[(0,)*10]
    if q%2==0:
        expected.append(tuple((q//2)*j for j in (0,0,1,1,1,0,1,1,0,0)))
    assert sol==expected
    print(q,sol)
```

## Discovery graph and next test

Hopf audit -> symmetry representation -> character projection -> integer cycle lattice -> Smith certificate -> residual phase entropy / exact query success -> integral torsion obstruction. Transfer to GBC restricted cycle access, GE finite abelian phase invisibility and causal observation, CSP integral incidence consistency (not gravity), Tensor Character symmetry projectors. Classical homology, Smith normal form, and projective frame reconstruction are prior art; the joint resource interpretation and explicit full-rank yet exponentially ambiguous ray family are a synthesis candidate, not a claimed global breakthrough. Next: determine if actual flagship observation interfaces produce nonprimitive cycle sublattices (rather than artificially chosen triangle menus); then derive noisy stability and minimal repair under its admissible observations. Keep local conditioning and global ambiguity separate. No universal CI or Wyner theorem inferred. Independent scrutiny pending.
