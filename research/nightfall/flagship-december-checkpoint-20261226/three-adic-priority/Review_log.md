# Review log · version 1 · 26 December 2026

## Scope and evidence

The saved supplemental PDF has SHA-256 6d610e59f13b986c2190054f155480ffb6f510834d6a6d9c0cba11d6745bcc2a. The unmodified original source ZIP has SHA-256 14cc0530c560589de3ca8156f7e90e241f0ef54410649c9e5e7faf59d240fc54. The PDF inside that ZIP and the supplied separate PDF agree. The baseline replay was run with the core, lean and paper modes in that order. The saved log includes the byte comparison after pdfLaTeX and the 11 named Lean statements. The original traversal tests the specific phase (-3+4i)/5. Neither the archived single-phase tests nor the added two modular traversals constitute external review.

The dated literature check combined web discovery, an arXiv-oriented literature search and SciSpace queries with targeted reads. Searches.tsv (lowercase first letter on disk) separates 132 web strings, five literature strings and four SciSpace strings. Prompts in groups can be submitted together. They include equivalents and failed leads. They do not measure independent evidence. The source register is selective and describes the portions relied on. Links normally go to publisher or arXiv records. Rediscovery should use titles, identifiers and the cited pages, since search rankings change.

No specialist patent search, translation of the full foreign-language record, exhaustive subscription search or unpublished-circulation inspection was undertaken. The publisher abstract for Nishimura and Ozawa is usable, with Fenner as the direct source for the field argument. An index and mirror surfaced the later Quantum Černý complexity of binary words preprint, arXiv 2609.40154. The official full text was inaccessible in this pass, so it is not used to establish or exclude priority. An inaccessible nonlocal computation preprint, arXiv 2609.40228, concerned a different spatial communication constraint according to its abstract. No decisive comparison relies on it.

## Falsification log

1. The hypothesis that the linear writer itself might be new failed. Reverse the three axes in Albeverio and Kozyrev's matrix. Addition of one of the three coset representatives recovers the draft maps. The broader claim that a single two-qubit test first yielded computation is likewise preempted by the STP literature.
2. Grudka and collaborators combine reset and preparation. The published conclusion explicitly qualifies the qutrit reset as approximate. Neither that paper nor an exact shortest-channel-word result can be transferred just by comparing word lengths. Test the objective, controllers, state space and permissible final labels together.
3. A phase-independent lower bound based only on finding a nonzero monomial was inconclusive on 28,660 representatives. No inference from those misses was used. Exact common-factor rejection completed the scan with both reductions. The detailed column in the final logs is the retained trace of the first attempt.
4. The null claim that the perfect orientation test persists for every phase fails at z=1. The exact two-stream error there is sqrt(15)/8. The stronger claim that z itself must have infinite order for this compiler fails at the order-three example. The remaining 16 phases excluded by the sufficient gate proof have not been classified for arbitrary circuits.
5. Ordinary coding methods give substantially better worst-slot bounds even with the original averaging convention. The count of guarded calls alone does not determine the randomized optimum. A common seed is independent of the source and the decoder is allowed full-block access. Minimizing worst global word error would be another problem.
6. The Bell control has a short derivation from existing local testing trade-offs. Preserve it as an explanatory example. The extended-system claims must keep the distinction between all mathematical binary projections and a restricted experimental menu.

## Why the computation is exact

For a quiet word of length d, work with the polynomial matrix of its Kraus product scaled by 2^d. Each coefficient component grows by at most a factor of four per call, so the signed 32-bit storage bound is 4^10 = 1,048,576. The modular products in the reduction use signed 64-bit integers. Each modulus is checked for primality by trial division and each proposed square root of minus one by direct multiplication. There is no grid of phase values. The greatest-common-divisor criterion on page 5 uses preservation of the degree of one stripped polynomial. Without that safeguard a positive-degree common factor could be lost under a bad reduction.

Rows with a nonzero monomial cannot vanish at any nonzero phase. If such rows cannot settle all requested outputs, the checker tests all required masks by the polynomial argument. The four length ranges include all adaptive controllers because the all-quiet history is unique for each fixed policy. Randomized zero-error guarantees cannot evade the test by mixing failures. Evaluate on the full-rank maximally mixed input and sum the nonnegative forbidden probabilities over the policies. All words and wire choices at a bounded horizon form a finite set.

The independent small tensor construction in witness.py uses permutation matrices and Kronecker products. Exact simplification is necessary for the complex completeness identity. An initial syntax-level equality check left equivalent symbolic terms uncombined. Expanding them resolved the issue without tolerances. The symbolic witness check does not enumerate all short words.

The two coding roots are isolated in (0,1/2) where both left sides increase. For u=k/N set Q=N^N / [k^k (N-k)^(N-k)]. The converse compares Q^9 3^(3k) 2^k with 2^(3N). The achievable endpoint compares Q 17^k with 2^N. Both comparisons clear integer denominators. Only the preliminary choice of k uses floating point. The bounded intervals come from exact sign checks on adjacent integers. These arithmetic checks validate the endpoints conditional on the entropy proofs.

## Dependency and transfer map

| Problem | Representation | Mechanism and check | Limitation and transferable step |
| --- | --- | --- | --- |
| Port order | Quiet three-dimensional unitary | Convex hull of three eigenvalues and a symbolic determinant | Distinguishability is pairwise. Use the same comparison for any common-click instrument with an invariant quiet space. |
| Reset | One all-quiet path | Forbidden rows of a polynomial product and exact gcd rejection | Applies to nonzero one-parameter families when degrees survive reduction. Additional hardware changes the optimization. |
| Coding | Two spectator responses and an orientation bit | Conditional Fano inequalities, symmetric random codebooks, exact logarithm comparisons | A decoder with shared randomness need not implement every test in one physical shot. Adapt the method to other conditional signatures. |
| Control | Bloch rotations and a Zeno bus | Finite-order trace obstruction, compact rotation closure, finite synthesis | The proof is sufficient. It gives no general gate sequence length optimum. |
| Observation access | Uniform tightness or quasi-local pullbacks | One prefix for a compact promise, separated diagonal effects otherwise | The class of targets matters. Separate uniform approximation of one target from access to every target. |

## Next independent tests

The main falsifier is an earlier construction matching the actual resource tuple in the review's second page. A second team can check the reset lower bound by an unrelated characteristic-zero polynomial traversal, then inspect the distinction between conditional pairwise and one-shot identification. The randomized gap could be narrowed by comparing the optimal joint information cost of all admissible signatures with the best symmetric decoder. These are possible follow-up tests, not claims of a completed classification.
