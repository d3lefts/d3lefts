# Paper III local checkpoint — 2026-11-25

Manuscript: Adaptivity, Continuity, and the Exact Limits of Real Phase Retrieval, source SHA-256 `1a4358d784ac8238005243fce506fa3bcb2b6b7624bc1b618750335a554329d2`.

Newly compiled full-scope `lem:prefix`: `Nightfall.PaperIIIRestrictedPrefix.genuine_prefix_symmetrization`, source lines 129–145 of manuscript. All finite stages receive arbitrary Boolean colours (equivalent to a U/V partition). The map on an arbitrary set X is continuous using only actual prefixes from arbitrary D; parity holds globally, and every common zero gives the original actual transcript collision. The comparison coordinates are twice the paper's averaged rows, hence have identical zeros and characters. Sign-invariance assumptions are not needed for the stronger formulation. Compile exit 0; fresh `leanchecker -v PaperIIIRestrictedPrefix` exit 0; axiom list propext, Classical.choice, Quot.sound. No independent non-author review claimed.

Prior twelve Paper III source modules compiled locally in the restored environment; `PaperIIILocalCheck` and `AnnularDesignSharp` also passed imported-environment fresh replays. They certify conditional causal threshold, balanced decoding, normalized adaptive upper and fixed-design sharpness, not universal minimax.

Previous cross-session coverage index at commit 3de6dd1ac01e830d334e8e14550366c714969dd5 reported 3 full, 6 partial, 14 unmapped, 1 external. This checkpoint establishes one additional full claim; other prior coverage labels are not independently re-audited in this run. Manuscript-wide end-to-end certification NOT established. The latest source-explicit topology terminal still requires the actual regular zero-fiber manifold construction and boundary identification; Stiefel and mixed topology, complete minimax, projector and noise theorem compositions remain. No assertion that the written proof is invalid.

No remote workflow initiated, no repository mutations. Toolchain restored by downloading immutable pre-existing runtime chunks and checking all 54 against the existing manifest. No full runtime bundled (2.697 GB compressed). Local toolchain path `/mnt/data/lean-workbench/runtime` is available in this session only; no cross-session persistence assumed.

Replay from this directory with pinned runtime present:
```
sha256sum -c SHA256SUMS
export NIGHTFALL_RUNTIME=/mnt/data/lean-workbench/runtime
python build_incremental.py PaperIIIRestrictedPrefix AnnularDesignSharp PaperIIILocalCheck
R=$NIGHTFALL_RUNTIME
export PATH="$R/lean/bin:$PATH"
export LEAN_PATH="$PWD/build:$R/mathlib-lib:$(printf '%s:' "$R"/packages/*)"
leanchecker -v PaperIIIRestrictedPrefix
leanchecker -v AnnularDesignSharp
leanchecker -v PaperIIILocalCheck
```
