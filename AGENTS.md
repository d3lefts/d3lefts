# NIGHTFALL repository operating instructions

Read `research/nightfall/TEAM_ROLES_20261029.md` and the active assignment before research. **Lean certification runs on GitHub Actions using `.github/actions/setup-nightfall-lean` and `docs/lean-compiler-lock.json`.** Do not install, restore, require, or substitute a local Lean/Mathlib compiler in the ChatGPT research sandbox (4 GiB memory constraint). Local work is source editing, exact non-Lean computation, and receipt inspection only. Do not remove or replace the pinned GitHub workflows with local infrastructure. Reuse authenticated exact-source named receipts and exact-pin dependency caches; do not rerun unrelated proof closures. Preserve all proof sources, claims, and receipts. New certification requires exact source identity, actual successful kernel checking and named axiom audit; metadata checks alone are not certification. Compiler pin changes require separate authorization and compatibility verification.

Kernel execution is independent of metadata, Proof Passport, source-custody inventory, novelty, and manuscript-completeness checks. Pin verification, exact compiled source identity, actual Lean exit status, and named kernel/axiom audits remain mandatory for proof receipts. Compile implemented declarations even when registries are stale or other claims are unfinished. Reconcile registries before publication or source promotion, not as a prerequisite to running Lean. Release completeness is a separate fail-closed gate; no incomplete proofs are promoted. Do not compile intentionally undeclared challenge identifiers as ordinary CI. Keep actual compiler jobs independent of metadata jobs (`needs` is forbidden for non-kernel prerequisites). Preserve exact-source receipts and report kernel and publication status separately.

## Manuscript certification process (mandatory; added after the Tensor Character v2.1 incident)

1. **One environment per manuscript.** All Lean for a manuscript lives in one plain-module
   project `research/nightfall/<manuscript>-e2e/project`. Existing proven files are copied in
   once (renamed only to avoid module-name clashes), never duplicated across units, and never
   forked into divergent definitions.
2. **Statements first.** Before proof work, write `Main.lean` stating every manuscript result
   (theorems, lemmas, corollaries, explicit constants, asymptotic claims) over the actual model,
   with only the manuscript's hypotheses. Record its SHA-256 in the coverage file. Later commits
   may not change `Main.lean` statements without the author's sign-off.
3. **Day-one gap report.** The first message to the author lists every manuscript result that has
   no Lean source. Infrastructure work never substitutes for writing missing proofs.
4. **Feedback before pushing.** Use the cached dev compile (`nightfall-tc21-dev.yml` pattern,
   `scripts/nightfall_dev_compile.py`); wait for the run's diagnostics before the next push.
5. **Certification = one run.** `scripts/nightfall_source_replay.py` with `modules: ["Main"]`
   compiles the environment, runs `leanchecker` on every module and audits the axioms of every
   endpoint (only `propext`, `Classical.choice`, `Quot.sound`). Coverage maps each manuscript
   obligation to a declaration in that single environment. Progress is reported per manuscript
   result, never as a count of declaration names. Conditional terminals whose hypotheses are
   another lemma's conclusion do not count as covering a manuscript result.
