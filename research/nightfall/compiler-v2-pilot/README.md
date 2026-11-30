# NIGHTFALL compiler v2 isolated pilot (v0.1)

Status: staged, not activated or certified. Existing workflows and receipts are not changed.
Baseline: 8cbd6ce91dc7c2797f9acb619c192f2002be6e7f. Objective: reduce custom build orchestration while adding independent theorem-statement and kernel validation for new results.

## Design
- Development: native Lake target builds, with Lake tracking actual dependencies. Use one independent Lake project per research lineage; never copy arbitrary object files into the Mathlib package. Preserve exact toolchain and dependency manifest. Existing research workflows continue to operate.
- Publication: separately authored and reviewed Challenge, Solution, and comparator configuration; run the bundled `lake comparator --paranoid` with its sandbox enabled. A green build alone is not equivalent to statement comparison. Challenge's deliberate sorry is not a solution axiom.
- Cache: native Lake incremental outputs within the same trusted project; no cross-branch custom object cache or automatic proof-receipt reuse in this pilot. A whole-project fingerprint is a conservative provenance label, not a proof or exact per-module cache key. A changed imported file invalidates the label even when an endpoint is unchanged. Future remote reuse requires a trusted producer, immutable toolchain/platform/manifest and full transitive build inputs. Do not recertify historical results.
- Installer: official x86_64 Linux release archive of the existing compiler, SHA-256 checked; no mutable elan installer, no source build, no local installation. Mathlib is not needed for the tiny fixture. Production Mathlib setup remains unchanged pending validation.
- Security: no sandbox bypass, no secrets, no release credentials, no unreviewed challenge/config, no acceptance based on grep alone. GitHub-hosted disposable runner; fixture only. Receipt hashes detect input changes, not authenticity; bind receipts to CI commit/job identity.
- Evidence: collect exit status and full output. Only a successful positive and all negative controls rejected with expected diagnostics permit pilot acceptance. A startup failure, unknown failure, or missing checker is a blocker, not a passing negative test.

## Cheapest experiment
Copy the branch-restricted workflow template into a dedicated pilot branch under .github/workflows **after** runner coordination and review. GitHub manual dispatch requires a default-branch workflow, so this template instead uses a narrowly scoped push trigger on the pilot branch. Do not merge it or activate it on main. The template uses a separate no-Mathlib workspace and no shared caches. It does not modify the original compiler lock or workflow.

Python-only preflight (no Lean):
```sh
cd research/nightfall/compiler-v2-pilot
python3 -m unittest -v test_fingerprint
```

Hosted pilot from the repository root:
```sh
bash research/nightfall/compiler-v2-pilot/run-fixture.sh /tmp/nightfall-v2-evidence
```

Positive: same theorem statement, valid proof, all bundled kernels. Negatives: changed statement; forbidden axiom; sorry; broken elaboration. The last must fail compilation; the others must be rejected by Comparator. First validate each of the three semantic negatives is elaboratable, so build failures cannot masquerade as successful negative tests. The first hosted run also establishes sandbox compatibility and records timings. No production rollout before this result and independent review. Later compare a small *new* Mathlib-backed target against existing CI; no duplicate historical compilation.

References (checked against exact release): https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/lake/Lake/CLI/Help.lean ; https://github.com/anthropics/formal-math/tree/main/vp-vnp ; https://github.com/leanprover/lean4/releases/tag/v4.36.0-rc2 .

## v0.2 sandbox compatibility experiment
Run 46359957623 passed provenance tests, verified the release digest and Lean commit, and built all four semantic fixture modules. Comparator then stopped before comparison with `bwrap: setting up uid map: Permission denied` on Ubuntu 24.04. The next run uses GitHub-hosted Ubuntu 22.04 and a real namespace probe before toolchain download. No AppArmor/sysctl policy changes, no sandbox bypass, no production changes. Rejection diagnostics now match the pinned upstream Axioms.lean and Compare.lean source; infrastructure errors fail closed. Stop after this run for evidence review; if 22.04 is unavailable or blocked, investigate a narrow distro-provided AppArmor profile on a disposable 24.04 runner, not global security relaxation.

## v0.3 evidence and diagnostic fix
Run 46360701811 (job 141654970747) established Ubuntu 22.04 sandbox compatibility, positive statement comparison, acceptance by all six kernel verification modes, and all four negative exit codes with the intended diagnostics. The job itself failed solely because the final harness regex expected the location before 'error:'; Lake reports 'error: BrokenProof.lean:2:46: Type mismatch'. Fix the regex and assert all six kernel acceptance lines. No mathematical changes or production integration. Re-run only the tiny fixture to validate the corrected harness, not any historical research theorem.
