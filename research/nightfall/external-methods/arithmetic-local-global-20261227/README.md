# Finite arithmetic layers and proof-sensitive observation

External-source transfer, 2026-12-27. See [family 387 intake](../../external-ingestions/2026-12-27_OPENAI_MATH_387.md) for exact provenance, eleven Comparator endpoints, distinctions between configured and observed verification, and manuscript scope. These are finite algebra / representation-theory mechanisms and diagnostic transfers, not independent proof of the external arithmetic theorems or a priority claim.

## 1. A stable observation plateau is a certificate only with a structural law

The source is SAC II, [TeX lines 30422–30553](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L30422-L30553), "A certificate of spanning". Under its Selmer comparison and exactness, for a point-generated subgroup P of A(k), C=A(k)/P and the Tate–Shafarevich group T, its normalized level length b_m obeys an exact-sequence cardinality model:

    0 → W_D(C/p^m C) → B_m → W_D(T[p^m]) → 0 .
    b_m = log_p |C/p^m C| + log_p |T[p^m]| .

For finitely generated C and finite T[p^∞], let r=rank C and e_i list the positive p-primary cyclic exponents of C and T together. Then the elementary divisor decomposition gives

    b_m = rm + Σ_i min(e_i,m),
    b_(m+1)−b_m = r + #{i:e_i>m}.

The increments are nonnegative and nonincreasing. Equality at adjacent levels certifies r=0 and bounded p-primary exponent at once; conversely finite p-primary torsion ensures such equality eventually if r=0. This is not a universal rule about monotone ledgers: (0,1,1,2) is an explicit negative control.

Adjacent maps are additional observations, not merely redundant lengths. For the specified upward multiplication map C/p^j C → C/p^(j+1) C, a cyclic p^e summand contributes one normalized length to the kernel precisely for e≤j, while a free factor contributes zero. For downward multiplication T[p^(j+1)] → T[p^j] the cokernel has the same threshold. Thus the upward kernel and downward cokernel sequences separate the two sources of torsion by first differences. Second differences 2b_j−b_(j−1)−b_(j+1) recover their combined cyclic multiplicities. The finite group formulas follow directly from multiplication by p on Z/p^e and require no claimed arithmetic theorem.

**Transfer:** in the flagship's resource/certificate filtration, a stopping policy may safely replace an unbounded continuation by adjacent equality only upon proving the relevant discrete-concavity/nonreactivation law and exact comparison. Preserve both directional transition witnesses to split indistinguishable length defects. Candidate research step: identify a filtration of certificate quotient modules with bounded p-primary increments and verify actual transition maps; do not infer this merely from observed plateaus or equate it with existing EFSC torsion-coset certificates. An efficient finite test assumes access to adequate arithmetic local and global data; it is not a bound on computation or search for points.

[Independent checker](check_finite_layers.py) enumerates cyclic maps directly, then all finite profiles of up to three cyclic factors in each component, exponents 1–4, rank 0–3, primes 2,3,5 and levels 0–5. [Receipt](check_receipt.txt). This does not implement W_D, Galois comparison or Selmer calculations.

## 2. Minimal cyclic-subgroup rank report design

Read the source [Artin-twisted rank challenge](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/EquivariantBSDRank.lean#L168-L189) and [solution endpoint](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/EquivariantBSDRank.lean). Its arithmetic-to-analytic rank equality is an upstream claim, not replayed here.

Elementary finite-group result: for finite G and rational finite-dimensional G-module V, reports r_H=dim_Q V^H indexed by conjugacy classes of cyclic subgroups determine its complex character and all complex irreducible multiplicities. Rational characters are constant on generators of a given cyclic subgroup H, since those generators act with Galois-conjugate eigenvalues. Writing chi for the character and g_D for a generator of D,

    |H| r_H = Σ_(D≤H) phi(|D|) chi(g_D).
    chi(g_H) = (1/phi(|H|)) Σ_(D≤H) mu(|H|/|D|) |D| r_D.

Here phi and mu are Euler's totient and the arithmetic Möbius function. The first equality follows by averaging over H, partitioning elements by their generated subgroup; the second is ordinary divisor inversion. The irreducible multiplicities follow from the character inner product.

Minimality over **arbitrary** rational finite G-modules: let H range over cyclic conjugacy-class representatives. The characters of Q[G/H] evaluated at g_C give a matrix whose entries count cosets fixed by C. Entries vanish unless C conjugates into H; ordering by subgroup order gives a triangular matrix with positive diagonal (for distinct classes of equal order entries vanish). The character-to-rank transform above is invertible, so the report-by-permutation-module matrix is invertible. Omit any row; a nonzero rational null vector exists in the remaining matrix. Clear denominators and split positive/negative parts into two nonnegative permutation-module multiplicity vectors. They describe actual rational G-modules with identical retained reports and different characters. Thus no row may be discarded uniformly. For S3, report order H=1,C2,C3: sign+standard vs trivial omits the first; sign vs trivial omits the second; standard vs trivial+sign omits the third. These are representation-theoretic witnesses, not realizability claims for Mordell–Weil modules.

For V=A(F)⊗Q, V^H=A(F^H)⊗Q: averaging a rational linear combination of points over H gives a rational point combination over the fixed field after clearing denominators; invariants modulo torsion agree. Hence arithmetic rank reports determine character multiplicities. The identification with analytic twisted orders further requires the upstream rank theorem, not established by this finite result.

**Transfer:** this is an exact report-selection and minimal separating design in a constrained model, complementing rather than replacing NIGHTFALL's general certificate laws. No general fixed three-observation bound follows; number of cyclic subgroup conjugacy classes can be arbitrarily large.

## 3. Tensor before invariants: hidden dual sectors

For finite inertia quotient I and finite-dimensional complex I-modules V,W, write irreducible multiplicities a_lambda,b_lambda. Schur's lemma gives

    dim (V⊗W)^I = Σ_lambda a_lambda b_(lambda*)
    = dim V^I dim W^I + Σ_(lambda≠1) a_lambda b_(lambda*).

Thus equality to the product of individual invariant dimensions holds iff no matching nontrivial dual sectors occur. For unitary representations the averages P=(1/|I|)Σ_i rho_V(i)⊗rho_W(i) and Q=P_V⊗P_W satisfy PQ=QP=Q, and P−Q projects onto the additional invariant sector. For I=C2, sign⊗sign is trivial despite both individual invariant spaces vanishing. This is why an inertia condition in a tensor-twist Euler factor must be applied to the tensor representation, not to separate invariant dimensions.

**Transfer:** a concrete failure of premature local quotienting, relevant to NIGHTFALL's resource filtrations, tensor closure and correlated recovery. It is a standard Schur/averaging mechanism, not a priority claim or a new result about all tensor filtration laws.

[Independent checker](check_artin_transfer.py) exhausts 125 S3 and 256 C2² multiplicity profiles, exhibits three omitted-report witnesses and checks 8,771 cyclic label-pair tensor identities. Both checker contributions were independently executed in this intake; they are finite tests, not full formal theorem certification.

## Deeper determination crosswalk

[Loss, tensor amplification, point edit saturation, and invisible graded cohomological defects](SAC_NIGHTFALL_DETERMINATION_CROSSWALK.md): directly identifies finite SAC capacity with target ambiguity, relates zero capacity under erasures to NIGHTFALL's certified point obstruction ideal, and traces the arithmetic determinant obstruction through SAC II and IV. Includes 172,978 additional exact finite cases; separate from the first intake and no upstream Lean replay claim.
