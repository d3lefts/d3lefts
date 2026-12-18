# Independent 73a finite audit of Liu v1.0.0

Source is Xinyue Liu, pinned repository commit 62e36740a1e6164880221ab7e5ee6cd1907ef477 and release assets v1.0.0, as linked by Tao optimizationproblems PR #870. This is an AI-assisted, independently written computation audit, not an end-to-end Lean replay and not a peer review of the full proof.

## What was independently reimplemented and executed

- `verify_d.py`, using Python big integers and no author code, decodes both certificates for each of T_1_2, T_1_3, T_1_4 and T_2_5. It checks admissibility of requests, forward/inverse modular permutations, exact determinant/cofactor bounds on the 3^4 coefficient vertices, all link domination tests, exact branch partition, and strict negativity for every one of 1,018,999 terminal leaves. All eight of these native_decide predicates passed. A short case rejected both truncated and trailing-byte mutations of its input.
- `verify_scan.cpp`, driven by `verify_overlap.py`, independently evaluates the integer point filters in each of four `Geo4.Grain.*.exactList` declarations from the pinned literals. Each scan checks all 970,299 points in its specified box; the ordered outputs for T_1_1, square pyramid, bipyramid 1_1 and bipyramid 1_2 are exactly 424, 97, 36 and 24. A scan is one native predicate, **not** that geometric case or its complete transitive closure.
- `verify_overlap.py` matched all 62 Lean catalogue literals to the released case receipt and matched all 52 non-tetrahedral Lean cases to the paper mark sets by literal point-set equality. Among the 25 native-dependent Lean cases, 20 are in the paper catalogue and 5 are tetrahedral.
- `verify_scope.py` checks the actual entry and its source-level reduction boundary: nonzero integer linear form, ordinary interior, and arbitrary convex hollow set with nonempty interior for the upper theorem; compact bodies for the sharp supremum equality; exactly 207 project imports in the separate reduction closure with no proof-hole/native markers found. This is source inspection, **not** typechecking or a Mathlib axiom audit. The reduction takes All62 as an input, which the combined statement discharges via Geo4.accepted.

## Separately executed author manuscript code

The paper and Lean share the upper-bound conclusion but use different tetrahedron reductions. The paper proves a general upper bound for the marked tetrahedron branch via deformation, the minimum-direction combinatorics and a centroid argument. Its finite predicates were rerun: the short enumeration, the path estimate's 4,896 positive-definiteness checks, the author's alternate direct polynomial/Berkowitz evaluation with matching minimum principal minors, the centred Gram identity/eigenvalues, the arrow-partition counts 6/16/2, and a separate four-terminal rational example. This reruns author code, rather than being another new implementation. These checks do not prove the analytic premises (e.g. deformation/compactness and the lattice index argument) independently.

The paper's separate finite branch for 52 configurations concludes width at most 1970/577, strictly below 2+sqrt(2), with the cube treated analytically. Its separate structural assertion at 1970/577 is not the final Lean theorem. The long main manuscript replay was started from clean SHA-verified input, but `paper_full_incomplete.log` is a checkpoint and not a PASS. No all-25 native replay, complete proof audit, fresh Lean build, or marker-removal recommendation is made.

## Reproduce

Pinned sources for the two audience-downloadable archives:
- https://github.com/liuxinyue743-wq/three-dimensional-flatness/releases/download/v1.0.0/Flt3-Lean-20261215T023820581008Z.zip
- https://github.com/liuxinyue743-wq/three-dimensional-flatness/releases/download/v1.0.0/Flatness3_Supplement.zip

The sha256 digests are hardcoded in the verifiers and are compared to the values in the pinned repository's SHA256SUMS. Run `bash replay.sh /path/to/Flt3-Lean-20261215T023820581008Z.zip /path/to/Flatness3_Supplement.zip` using Python 3.12 and G++ (tested with Debian 14.2). Neither upstream archive is redistributed. The manuscript replay can be completed separately by extracting the manuscript ZIP anew, running `sha256sum -c SHA256SUMS` and then `python -B -u verify_all.py -j 3`; upstream notes it may take hours. Full native-toolchain replay instead requires pinned Lean 4.36.0 and built Mathlib v4.36.0, the source-rebuild commands in the pinned README, and enough compute for 20,013 project modules. A fast cached kernel replay does not rerun native decisions; neither a compiler nor native trust is removed by the work above.
