# Generation and Extraction v6 — manuscript proof provenance index

Frozen source-export PDF SHA256: `30ea043156c51b8650622a23c8083153676df840b38455413c83bc55482417c2` (75 pages; manuscript version 6, 2 December 2026). Frozen compiled PDF SHA256: `593242e43cd170bf2189e83c7262e1dcb9984d285edd1a0d2587f8242abe2ddc`.

**Author-side proof coverage: 42/42.** All 42 numbered theorem, lemma, proposition and corollary statements have proof provenance: 41 contain an explicit proof environment and Theorem 3.1 explicitly imports Paper I's named Lean theorem. This is a mechanical proof-presence audit, not an independent proof-validity review. Open conjectures, definitions, remarks and open problems are outside the denominator. The manuscript's original open problems remain open.

**Do not conflate proof presence, Lean-source mapping, compiled matching endpoints, and kernel-certified full statements.** A proof-source lead is not proof-equivalence or a fresh receipt. The table below identifies all proof loci in the frozen source plus existing repository leads and implementation obligations. It is not a claim that every historical Lean theorem has already been located. Full result coverage requires all clauses, hypotheses, constants and model bridges to match, with clean receipt provenance. Do not infer mathematical gaps from missing implementation mapping. Count named results, not helper declarations, for manuscript completeness; maintain receipt-level declaration counts separately.

| Result | Source PDF page | LaTeX label | Author proof | Lean source lead / integration obligation |
|---|---:|---|---|---|
| 3.1 | 8 | `thm:wyner` | Imported Paper I | Route1WynerGeneral.route1_wyner_general; run 81 includes inherited endpoint. |
| 3.2 | 8 | `prop:regroup` | Explicit proof | Route 1 theorem; tagged alphabet, degree preservation and read expansion transfer. |
| 3.3 | 9 | `cor:blocklocal` | Explicit proof | Route 1; independence/additivity and regrouping transfer. |
| 4.1 | 11 | `lem:var` | Explicit proof | Exact match: GEHarmonicSharp, GEOneQueryEffect, GEOneQueryConditional and GEOneQueryFourier. [focused receipt](https://github.com/d3lefts/d3lefts/actions/runs/47279223539/artifacts/15814437133). See COVERAGE for the constant shift, both inequalities, two-label sharpness and comparison. |
| 4.2 | 12 | `thm:onequery` | Explicit proof | GEQuotientPayment, GEHarmonic, GEEntropyPayment; original-label scheduler and conditional effect compression. |
| 4.3 | 13 | `prop:lognec` | Explicit proof | Historical Paper VII affine-posterior module; bent-function/BV lower bound transfer. |
| 5.3 | 17 | `lem:sign` | Explicit proof | Matching [kernel receipt](https://github.com/d3lefts/d3lefts/actions/runs/47266846948). `GEMixSign.lem_sign` and `decoded_self` in namespace `Nightfall.GEv6.Mix`: transcript-only subset selection and exact piece-sign identity. |
| 5.4 | 17 | `lem:condmean` | Explicit proof | Matching [kernel receipt](https://github.com/d3lefts/d3lefts/actions/runs/47267808851). `piece_posterior`, `cond_mean_decoded`, `blockG_mem_unit`, `blockG_lipschitz`: exact transcript posterior, class-pinched mean, range and squared bound with constant 4. |
| 5.5 | 19 | `lem:greedy` | Explicit proof | GEEntropyPayment, GEInfoTree, GEComponent; posterior minority-entropy greedy step. |
| 5.6 | 19 | `thm:mix` | Explicit proof | Exact match. GEActualCodeMixture, GECodeCosetTransport, GEMixTheorem and GEMixCoset give deterministic simulation on actual translated codewords, the rank and entropy read budgets and the zero-entropy clause. |
| 5.7 | 20 | `cor:subspace` | Explicit proof | Exact match. [Fresh kernel receipt](https://github.com/d3lefts/d3lefts/actions/runs/47505338268/artifacts/15926189738) verifies a common-subcode mixture reproducing the actual law and the exact quotient entropy correction. Apply the integrated §5.6 theorem to the refined common-code law with the §4.2 label-count cap. |
| 5.8 | 21 | `cor:symmetry` | Explicit proof | 5.6; invariance implies uniform conditional cosets. |
| 5.9 | 22 | `lem:indep` | Explicit proof | 4.2; independent read labels and uniform posterior; historical Paper VII affine-posterior. |
| 5.10 | 23 | `thm:reduction` | Explicit proof | 5.3–5.4, 5.9; compressed pinched effect and sign-law reduction. |
| 5.11 | 24 | `cor:compose` | Explicit proof | 3.1, 5.10; decoded-sign simulation and error accounting. |
| 5.12 | 24 | `cor:signinfo` | Explicit proof | Exact match. [Fresh kernel receipt](https://github.com/d3lefts/d3lefts/actions/runs/47504835498/artifacts/15925394847) identifies the actual sign decoder’s entropy charge with I(X;ε(W)) and bounds it by I(X;W). The same selected signs and the integrated §5.6 simulator and §4.2 label-count cap give the claimed read/MSE bounds. |
| 5.13 | 27 | `cor:quadratic` | Explicit proof | 4.2, 5.6, 5.8; cited quadratic converse to polynomial method requires formal dependency/bridge. |
| 6.1 | 29 | `prop:zeroerror` | Explicit proof | Exact statement match in GEFaithfulTensorCopies and its imports; [kernel receipt](https://github.com/d3lefts/d3lefts/actions/runs/47316000724/artifacts/15830859320). See COVERAGE for the clause mapping. |
| 6.2 | 30 | `prop:mu` | Explicit proof | Full-rank equality case, compactness and maximal-correlation operator identity. |
| 6.3 | 30 | `prop:vanishing` | Explicit proof | 6.2; cited maximal-correlation tensorization/data processing, entropy/event argument. |
| 6.4 | 32 | `prop:ghz` | Explicit proof | Historical GHZTwoRayMeasurement and AmbientGHZMeasurement are related source leads; Pauli-weight marginal identity requires matching. |
| 7.1 | 33 | `lem:coarsen` | Explicit proof | GEWyner.product_generator_cut_common, GEGK; run 81. |
| 7.2 | 34 | `thm:onepot` | Explicit proof | GEInfoChain, GEInfoTree, GEGK, GEWyner; inherited Route 1; Pinsker/read scope. |
| 7.3 | 39 | `thm:slowleak` | Explicit proof | 3.1, 7.2; source-defined certificate/observation calculus and slow-leakage transfer. |
| 7.5 | 42 | `prop:supportcore` | Explicit proof | Exact statement match in GEComponentPosterior and its imports; [kernel receipt](https://github.com/d3lefts/d3lefts/actions/runs/47315783510/artifacts/15833315499). See COVERAGE for the clause mapping. |
| 8.1 | 43 | `thm:center` | Explicit proof | Matching clean statement across `GESupportCommon`, `GECompressedCenter`, `GECompressedStar`, and `GESeedEntropy`; [prior replay](https://github.com/d3lefts/d3lefts/actions/runs/47046014044) and [Lane B replay #277](https://github.com/d3lefts/d3lefts/actions/runs/47265618544). |
| 8.2 | 44 | `prop:blockcore` | Explicit proof | GEBlockMaximal, GESupportCommon, GEBlockGenerator, GEBlockConditioning, GECanonicalBlockClass; maximal common reach classes, exact block-cost split and adaptive posterior. |
| 8.3 | 45 | `thm:overlap` | Explicit proof | Exact match. GELocalMoveDim, GESeedEntropy, GEActualCharacterMarginals, GEParallelOptimum and GEFixedPartitionOptimum cover the common value, parallel cost, gap and fixed-partition dual total correlation. |
| 8.4 | 46 | `thm:weyl` | Explicit proof | Exact match. GEActualLocalSpan gives direct and t-fold ranks, GEBlockAlgebraDim gives the generated algebra dimension, GEInvisibleHermitian gives the real kernel dimension, and GEPhysicalStateDetermination proves separation of density matrices iff the direct rank is full. |
| 9.1 | 47 | `cor:tensorcomp` | Explicit proof | TensorCharacter source lead, 8.3–8.4; intersecting code geometry and rank filtration. |
| 9.2 | 48 | `prop:ballcount` | Explicit proof | Manuscript cites pair-XOR classification; locate exact historical count and strengthened depth endpoints. |
| 10.1 | 49 | `thm:taskcurve` | Explicit proof | GEQuantumRecovery, GEQuantumAttainment, GERelationChannel; PSD/gate bridge and failure tradeoff. |
| 10.2 | 51 | `prop:classicaltask` | Explicit proof | Exact match. GEActualTaskRecovery bounds adaptive recovery and exhibits a fixed attaining set. GETaskComparison and GEQuantumSliceOptimum give equal-budget dominance. GEClassicalParity, GEParityPath and GEParityQuantumLower give classical and quantum parity costs for arbitrary u. |
| 11.1 | 52 | `thm:shadow` | Explicit proof | Exact match. GETensorShadowManuscript gives the full bit-normalized chain, complementary equality and saturation threshold on the ambient objective. GETensorShadowMaxima proves the finite maxima attain. |
| 11.2 | 53 | `cor:robustshadow` | Explicit proof | Matching clean statement: `Nightfall.GEv6.robust_known_support_bits`; both bit-normalized inequalities, [replay #241](https://github.com/d3lefts/d3lefts/actions/runs/47249259618). |
| 11.3 | 54 | `prop:14bits` | Explicit proof | Exact statement match: GEOrderFourLocalityFive, run #635; actual ambient lower bound and attaining law, using a certified alternative 14-dimensional test space. |
| 11.4 | 55 | `prop:fourierdual` | Explicit proof | GEWalshCollision, GEShadow, GEConcreteShadow; atom majorant and entropy bridge. |
| 11.5 | 55 | `prop:shadow34` | Explicit proof | Exact sign-off: GEOrderFourShadowManuscript and GEAnnihilatorWitnesses, run #649; ambient entropy brackets and avoiding subspaces. |
| 11.6 | 57 | `prop:collisionopt` | Explicit proof | Exact sign-off: GEOrderFourCollisionOptimal proves the two attained certificate minima in run #609; underlying Walsh feasibility and no stronger certificate are both certified. |
| 11.7 | 58 | `thm:linear3` | Explicit proof | GEShadowLinear, GEShadowOptima, GETightExclusion, GEReadoutShadow; affine law and equality characterization. GEWalshEntropyEquality and GEWalshSpatialEquality have focused receipts for the 512-point uniform law and spatial equality, respectively. GEOrderFourNineBitSupport instantiates both on the real F* certificate (runs #622 and #648), including the Fourier restriction. |
| 12.1 | 61 | `thm:bellmanexact` | Explicit proof | Exact statement match across GEManuscriptBellman, GEJointPearson, GEBoundedHistoryCertificate and GEInformativePolicy; [focused kernel receipt](https://github.com/d3lefts/d3lefts/actions/runs/47271677720/artifacts/15811347389). |
| 12.2 | 63 | `thm:genrelation` | Explicit proof | GERelationAttainment, GERelationChannel; clean run 47046820069 plus GEGeneration (run 81). |

Historical source lead inspected at immutable commit `9b11f4bceffa8e10fea71b113588a2199de1daee`: `research/nightfall/seven-paper-closure-20261125/PaperVIIAffinePosterior.lean` (blob `9b731bd227b4d06d16281b96b473b6a454c55802`) includes actual adaptive trace/annihilator equivalence, quotient restriction lift, equal fiber counts and path-rank bounds. Its exact historical receipt still needs verification before being counted here. Related GHZ and TensorCharacter source modules are leads, not full statement matches. No theorem statements or proof sources are modified by this index.
