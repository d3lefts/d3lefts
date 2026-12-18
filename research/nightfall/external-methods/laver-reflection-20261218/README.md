# Uniform finite demand and proof-strength-relative certification — method intake v1

2026-12-18 · NIGHTFALL external-methods research, AI-assisted. [Source and verification dossier](../../external-ingestions/2026-12-18_LAVER_REFLECTION.md) · [finite calibration receipt](receipt.json). Source credit Rogerhu12 and the Laver-table literature. This note is a linked extension of the existing [discovery graph](../../2026-11-task-distinction-engineering/DISCOVERY_GRAPH.json), not a revision of its historical claim statuses.

## Research contract

Objective: determine when a family of finite certificate demands admits a single sufficient threshold, and keep its proof-theoretic strength separate from algorithmic and observation costs. Feasible scope: deterministic encoded programs and bounded arithmetic matrices in the upstream formal statement; for local transfers, finite exact verifiers and a fixed proof system with explicit totality assumptions. Strongest source checked: the pinned upstream PA derivations and actual successful integration logs in the dossier; no competing proof-theoretic source independently assessed. Best scoped evidence: upstream uniform prefix bound, as an implication under LT, and the local exact finite-table calibration. No quantitative improvement, general compiler speedup, or global NIGHTFALL complexity theorem established. Novelty threshold: an explicit representation-preserving transfer with a new necessary or sufficient condition, or a strict quantified separation after charging all relevant costs; a reformulation is not a discovery. Review plan: separate non-author checks of the quantifier order, proof-code interpretation and possible countermodels, followed by prior-art review. Limit the next experiment to a small synthetic finite suite, and stop if the proposed threshold gives no nontrivial saving or relies on an oracle.

## Transferable operators

| Operator | Mechanism | Necessary gate | Candidate target |
| --- | --- | --- | --- |
| Uniform demand packing | One trial supports a whole finite prefix of witness requests, rather than proving separate existence for each. | Construct the shared trial with the original parameters; show the bound for every requested input, not sampled inputs. | Generation and Extraction; batch certificates and finite-to-infinite lifting. |
| Proof-predicate replacement | Rewrite a proof while retaining its formula and parameter codes; encode the index shift in the proof system. | Prove forward/backward translations separately and establish quantified validity, including nonstandard codes if working internally in arithmetic. | Structural Complexity Theory of Optimization; priced transformations and reusable verification. |
| Complete-record domination | A threshold bounds the numeric code of a whole computation for a theory-provably total program. | Explicit register-machine encoding, proof of totality in the stated theory, conditional LT, and deterministic output uniqueness. | Knowledge Beyond Enumeration; distinguish determination, finding, certificate size and provable termination. |
| Aligned coupled trials | Jointly interpret finite geometric and arithmetic constraints at the same assignment. | A common realization; independent local realizations alone do not justify global compatibility. | Observation/certificate interfaces and finite-to-infinite closure; do not assume the methods transfer without a new proof. |

Discovery graph extension: finite period demand -> first-row orbit and threshold q -> bounded interpretation and coupled proof trial -> common trial length / proof predicate translation -> uniform witness or complete history -> independently specified PA endpoints and scoped external CI -> conditional LT, exact theories, semantic review not yet completed -> compare source-relative proof strength with certificate complexity. No direct implication to physical, noisy, randomized or competitive optimization models.

## Quantifier and cost distinction

In the standard natural numbers, **conditional on LT**, q is total and computable by searching successively through finite tables. A simple consequence of the upstream growth statement is that no deterministic register program computing q on every input can have its totality proved in any of the three specified theories: if it did, choose a sufficiently large k and x=k; its unique output q(k) would have to satisfy q(k)<c<q(k)-1. This is a direct conditional interpretation, not a separately formalized or priority-cleared theorem. It illustrates that computability and provable totality relative to a fixed theory are different resources. The conclusion does not imply that PA is inconsistent, that q is noncomputable, or that a numerical computation requires q(k) operations. The code c is a natural number in a particular encoding, not an invariant wall-clock or bit-length complexity measure.

In the optimization language, retain T, the proof system for totality and soundness, as an explicit parameter alongside feasible representations, observation rules and certification costs. Given a family of instances and a purportedly total certificate-finder, a theory-proof of totality plus a numeric bound is not automatically a uniform polynomial-time algorithm, resource lower bound, or certificate-compression theorem. Forward/backward proof conversions preserve existence of provability but may have radically different sizes and costs. The original source provides no bound of the type required for a priced morphism in our optimization theory.

## Exact finite calibration

An original small integer implementation uses labels 1,...,N (N represents cyclic zero), seed a*1=a+1 mod N, and the recurrence a*(b+1)=(a*b)*(a*1). Rows are constructed in descending order. A different validation condition exhaustively checks the left-distributive law on all triples, the successor law, adjacent-table projection, and least cyclic first-row periods by scanning all candidate shifts. No external source code used.

Run from the repository root:

```sh
node research/nightfall/external-methods/laver-reflection-20261218/check_finite_tables.cjs
```

| Level s | Table size 2^s | Least first-row period p_s |
| ---: | ---: | ---: |
| 1 | 2 | 1 |
| 2 | 4 | 2 |
| 3 | 8 | 4 |
| 4 | 16 | 4 |
| 5 | 32 | 8 |
| 6 | 64 | 8 |
| 7 | 128 | 8 |
| 8 | 256 | 8 |

Internal calibration: Node v24.24.0, 19,173,960 enumerated left-distributivity triples and 87,376 adjacent-table projection pairs, all passed (plus successor, range and cyclic period checks). Script SHA-256 `89dc139aed188fece2eec8a50e995f35bcd8bf175cad2fff9558da04614123da`. The finite plateau illustrates why extrapolating unbounded period growth from sparse levels is invalid. These checks verify only the finite implementations and observed period values; not LT, a uniform reflection principle, or independence. Constructor and checker were prepared and run in the same session, so this is not independent human review.

## Next decisive experiment (pre-registered, not yet run)

Use a fixed finite rule system encoding certificate tasks with alternatives (for example, exact interval-cover obligations) and a finite family of inputs indexed by 1,...,k. Freeze a deterministic complete certificate language and charge representation, acquisition, construction and checking separately. Compare independent per-input certificate search against a single jointly sufficient certificate carrying a coverage map; require every original input obligation to be reconstructed and validated exactly. Prediction: with repeated subobligations, shared witnesses reduce total checked bytes or work; alternatives: certificate collisions or translation overhead merely shift the cost, or uniform packing is impossible under the same budget. Exhaustively enumerate small cases with <= 12 obligations; test all missing-obligation, altered-parameter, weakened-claim and duplicated-certificate controls. Use a second verifier independent of the constructor, then request a non-author audit. Record timings only as implementation-specific; do not infer any asymptotic or proof-theoretic result from this benchmark. Stop after the small suite unless a strict charged separation survives all controls.

Reference integration: [flagship unification](../../FLAGSHIP_UNIFICATION_20261202.md) and the existing [deductive reasoning depth ingestion](../../external-ingestions/2026-12-10_DEDUCTIVE_REASONING_DEPTH.md) distinguish direct access, deduction depth and proof-carrying evidence. This intake adds the separate dimension of theory-relative totality as a candidate research direction. Prior arts, local formalization, and manuscript impact have not been adjudicated; no canonical claim or certificate status changed.
