# Canonical research catalogue

**Originally indexed:** 11 November 2026. **Q2 reconciled:** 17 November 2026. **Audience:** external mathematicians, reviewers, and reproducibility engineers.

This directory is the **canonical scholarly claim index** for selected principal results, supporting constructions and adverse experiments. The actual theorem texts, Lean sources, checkers, and historical evidence remain at their original paths: this migration is a *linking/metadata reorganization*, not a source rewrite. The historical [40-record selection](../nightfall/SITE_CURATED_40_20261030.json) and its 11 historical Proof Passports are preserved and not silently reclassified.


**November 11 publication-preflight revision:** [four-paper research and referee queue](../../papers/publication-preflight-20261111/README.md), [source-custody map](../../papers/publication-preflight-20261111/SOURCE_MAP.md), and [independent mathematical review gates](../../papers/publication-preflight-20261111/REFEREE_GATES.md). The selected machine registry now includes individually scoped SLD sharpness, Werner inverse-k continuation and exact 4/5-shuffle entries. These entries do not certify novelty or convert package-only N5 bytes into GitHub reproducibility; they remain active unrefereed research claims.

## Canonical current-status lookup — 17 November 2026

**Do not infer the latest theorem from this file's older historical prose or
the original 11 November `CLAIMS.json` publication catalogue.** Those entries
remain dated historical descriptions, not a continuously updated proof status.

- [`CURRENT_FRONTIER.json`](CURRENT_FRONTIER.json) and [`CLAIMS.json`](CLAIMS.json)
  both index the strongest **finite original-source** unrestricted Q2 coefficient:
  **C ≈ 105.41623981998771**, including the native heterogeneous finite
  alphabet theorem
  `Nightfall.InfinitePiQ2NativeHeterogeneousTerminal.native_heterogeneous_q2_105416_unconditional`
  in [`InfinitePiQ2NativeHeterogeneousTerminal.lean`](../nightfall/formalization/universal/InfinitePiQ2NativeHeterogeneousTerminal.lean),
  source blob `b1e9f129b5636cbe5132f0c77baa65ef39149eca`,
  strict pinned [run 44094971286](https://github.com/d3lefts/d3lefts/actions/runs/44094971286)
  (merged PR #702). The on-positive-support finite variant is separately
  certified under merged PR #740. The historical C105.741 and analytic
  C1228.356 results remain archived for provenance, not presented as the
  strongest current **finite** bound. Unrestricted sub-100 remains unproved.
- **Infinite-product Q2 is *not* kernel-certified.** The named
  `Nightfall.InfinitePiQ2Limit.source_q2_quadratic_limit` proves the
  arbitrary-index variance limit **conditional on uniform bounds for
  every genuine source finite-information projection**; the finite
  C105 theorem does not automatically supply those hypotheses.
  The separate [infinite claim](CLAIMS.json) records the open
  all-finite-projection source/table construction and its dependent
  Lean gates. No finite result is relabelled as an infinite theorem.
- [`ACTIVE_DEPENDENCY_CLOSURE.json`](ACTIVE_DEPENDENCY_CLOSURE.json)
  and its [maintenance contract](ACTIVE_DEPENDENCY_CLOSURE.md) identify
  two currently **open** end-to-end proof targets: the physical-quantum
  Bayes/POVM theorem and the F9 same-oracle asymptotic theorem.
  This is a dated source-bound *draft-PR* recovery snapshot; it is not
  a Lean compilation or automatic proof promotion.
- Execute `python3 scripts/check_current_frontier.py --self-test` for
  historical source/claim custody, then
  `python3 scripts/check_active_dependency_closure.py --self-test --summary`
  for active proof dependencies; optionally add `--live` to check
  the snapshot's source PR heads against current GitHub.

These machine checks validate **scope, lineage and dependency metadata**.
No successful workflow color establishes worldwide novelty, complete
physical assurance or an unproved imported premise.

## Read the evidence

- [Machine-readable claim registry](CLAIMS.json): exact status, dependencies, source access, evidence files, and unresolved review/priority gates. This registry is intentionally selective, not a count of globally original theorems.
- [Paper shelf](../../papers/README.md): referee-first narratives, including [Paper A](../../papers/exact-recovery/MANUSCRIPT.md), [Paper B](../../papers/spectral-adaptive-prediction/MANUSCRIPT.md), and [Paper C](../../papers/specialized-complexity/MANUSCRIPT.md), each pointing to a source of truth.
- [Dependency and certification protocol](DEPENDENCIES.md): what may be inferred, and what cannot.
- [Independent referee desk](../referee/README.md): decisive mathematical review briefs and how to submit a reproducible objection.
- [Historical preservation guide](../archive/README.md): source custody, superseded claims and release access.

## External research (not catalogue claim promotion)

[December 18 Laver reflection intake](../nightfall/external-ingestions/2026-12-18_LAVER_REFLECTION.md) records the exact upstream PA statements, source-pinned integration job and standard-axiom audit, along with an independent-statement-versus-extension distinction. It is externally attributed evidence, not a new entry in `CLAIMS.json`, an independently replayed NIGHTFALL certificate or a proof of the associated manuscript in full. The [method transfer](../nightfall/external-methods/laver-reflection-20261218/README.md) is separately scoped.

[December 18 representation-fiber intake](../nightfall/external-ingestions/2026-12-18_BADAPPLE_REPRESENTATION.md) documents external engineering, static source evidence, and a [synthetic observation calibration](../nightfall/external-methods/representation-fibers-20261218/README.md). No executable upstream payload is imported; this does not change the canonical original claim registry.

[December 19 OpenAI Math family 386](../nightfall/external-ingestions/2026-12-19_OPENAI_MATH_386.md) records six configured arithmetic-geometry targets and their distinct manuscript scope. The [method intake](../nightfall/external-methods/arithmetic-local-global-20261219/README.md) records candidate transfers only. No original claim or independent certificate is added.

## Status meanings (independent dimensions)

| Axis | What it establishes | What it does *not* establish |
| --- | --- | --- |
| `validity` | A theorem source, exact checker, or explicit unresolved proof claim | Historical novelty, publication acceptance |
| `source_status` | Availability and completeness of named public input objects | Valid mathematical argument |
| `review` | Whether a non-author mathematical review has been recorded | Whether the checker found a counterexample |
| `priority` | Whether source-to-source historical originality has been determined | Whether a theorem is correct |
| `dependencies` | Which repository claims are imported as premises | Automatic promotion from a green CI run |

**Kernel-checked scoped:** only the exact named Lean declaration with its source commit, axioms and imported premises. **Finite-exact replayed:** exact finite evidence, not a universal theorem. **Conditional:** result depends on a separately unresolved premise. **Analytic manuscript:** a written argument awaits a non-author proof audit. **Conjecture:** not established. **Retrospective/adverse:** preservation of a failed or scope-limited evaluation.

A public folder, paper title, PR, or successful website CI is not an independent referee report. Never promote a downstream result without closing every load-bearing premise and recording independent scope-matched review.

## Paper-series custody

The selected `NF-OBS-SPECIALIZED-20261111` catalogue entry points to Paper C's canonical Markdown, generated PDF/LaTeX, exact F16 checker and JSON receipt, checksum manifest and archive. Its status records all four component scopes separately. This is **not** an addition to the frozen 40 historical site records or 11 historical Proof Passports. The scholarly checker also validates the published Paper C bundle byte-for-byte without treating its finite replay as an external referee decision.

## Maintenance

Use `python3 scripts/check_research_archive.py` before submitting a change. The checker validates file paths, IDs, dependency acyclicity, status schemas, formal-proof provenance fields, and external-review stop rules. It **does not prove mathematics** or inspect external literature. Add a new claim only when a stable primary source and its distinct evidence gates exist. Preserve superseded evidence and reasons. Avoid adding the same result as a new claim merely because an agent or manuscript version changed.

Rights and citation: [Reuse and rights notice](../REUSE_AND_RIGHTS.md) · [CONTRIBUTING.md](../../CONTRIBUTING.md) · [CITATION.cff](../../CITATION.cff).

## November 12 dissertation synthesis (informational, not claim promotion)

[Identify / observe / certify — v0.4 research checkpoint](../nightfall/2026-11-information-cost-dissertation/README.md) includes the source-checked Turturean comparison, actual scoped Lean coverage through #408, a self-contained four-cost addressed-family proof with an exact checker, and explicit dissertation gates. This is a **synthesis and audit record**, not an additional kernel-certified or externally reviewed theorem; no `CLAIMS.json` statuses are promoted.

## Proof Passport v12 reconciliation — 12 November 2026

The [active registry](../../docs/active-proof-passport.json) and [visible overview](../../docs/active-proof-passport.html) now use the stronger **proposed** v9.2 scalar constant C₂≈1228.356, separate Theorem D's rank-r adaptive upper bound from its explicit lower examples, and list the exact compiled scopes of #407/#408. **Twelve claim IDs and their evidence statuses remain unchanged.** Neither the frozen historical eleven-passport collection nor approved original findings were altered.

Supporting source-bound dossiers: [quadratic/rank observability](../nightfall/2026-11-active-passports/quadratic-rank-observability.md), [four information costs](../nightfall/2026-11-active-passports/information-costs-identification.md) and [β-conditioned fixed observation](../nightfall/2026-11-active-passports/conditional-section-duality.md). The new independent finite checker is wired into active-passport CI; this is not universal formal certification, an external referee or a novelty verdict.
