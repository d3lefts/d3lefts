# Geometry Before Coherence v1.0 — source checkpoint (2026-11-30)

Exact PDF SHA-256: 8ce4bd5efa243ab3ad8a612eb1df42a77c1d96c1f03041951db558b1d24098ee.
Status: partial source candidates, unelaborated, not E2E-ready.

The actual recursive binary tensor evaluation code is represented by information
words Word L and physical sites Site L, with eval on three physical blocks a,b,a+b.
Candidate proofs implement addition, physical weight recursion, the lower distance
bound and matching word, and leading-coordinate parity.

Obligation ledger (numbering in v1.0):
- Theorem 1(i), Lemma 2: general coordinate-line iff triple dependence; uniform
  linear-image probabilities and unknown-label recovery; two-site impossibility;
  product Euclidean metric and exact minimal Gram rank 2L. Leading parity only implemented.
- Theorem 1(ii), Lemma 3: sharp minimum nonzero weight candidate implemented;
  injective evaluation, all basis weight words and dual line span remain;
  actual reduced matrices, off-diagonal cancellation, positivity and stabilizer
  unique determination among all density matrices remain.
- Theorem 1(iii): local restriction and tensor-product identities on actual
  complex coefficient tensors, additivity and monotonicity under assumed spectral
  price, strict positivity using the cited mean-width result. Not implemented.
- Theorem 1(iv), Lemma 4: suffix-information-set bijection, actual local decoding
  and tensor regrouping, exact price law and equilateral benchmark. Not implemented.
- Appendix: transfer the exact Tensor Character projection, establish generator
  and semigroup convergence on finite degree subspace; do not rerun unrelated TC31.

Existing literature (binary Segre geometry, stabilizer marginal theorem, and
Euclidean spectral price existence/mean-width) must be explicit hypotheses or
proved library facts, not untracked axioms. No geometry claim outside model class.
Next decisive test: pinned runner on actual code and recursive weight, then
general triple dependence and marginal equality. No replay selector for incomplete work.

## State lower-bound continuation

Marginals.lean adds candidates for evaluation injectivity, the exact distance interpretation, and outside-region agreement forcing equality below distance 2^L. The coherent/dephased reduced matrix entries are defined by the finite double sum with the complement-trace Kronecker delta; their equality is proved entrywise for all subsets below distance. This is a source-level formalization of the marginal lower-bound mechanism, not the arbitrary-density-matrix upper bound or a finished kernel receipt. Remaining bridge: identify these entries with actual complex matrix partial trace, exhibit full coherent vs dephased inequality, and prove stabilizer-generator sufficiency.

## Incidence continuation

Incidence.lean implements the actual recursively tensorized row and its binary dot evaluation, proves candidate row nonzero/injective, and formalizes the exact row-sum iff coordinate-line statement by induction and 27 local cases. This connects the row dependence classification to the actual code, not an abstract graph assumption. Uniform pushforward marginals, relabeling impossibility, and minimal Euclidean dimension remain separate proof units. All new source is pending elaboration.

## Actual coefficient tensor price separation

Price.lean constructs local linear coefficient maps on finite product bases, explicit diagonal embedding/extraction, the sitewise tensor product, and coherent/dephased coefficient tensors for the actual code. The universal factor-two identity follows from local monotonicity in both directions, additivity and nonzero scalar invariance. These are the stated spectral-price properties, not an assumption of the desired gap. The external Euclidean spectral-system existence and mean-width theorem remain scoped literature inputs. Still needed: explicit strict positivity and suffix regrouping/decoding. No compilation or certification dispatched.

## Generating checks and information-set decoding

CodeGenerators.lean constructs every minimum-weight basis word, proves it spans the recursive code through actual binary sums, characterizes the code by all coordinate-line parity checks, and implements the explicit information-set encode/decode equivalence with cardinalities. This supplies the two generating-check mechanisms and the suffix local decoding substrate; no claim yet of stabilizer density-matrix uniqueness or full tensor regrouping.
