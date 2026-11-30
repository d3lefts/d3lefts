# Tensor-character v1.2 / Compiler v2 — wave 1
Source: supplied manuscript, PDF SHA256 c1c112f211dbe3df4b1e9bcffd0853fe35cfb8651c14a0af5f207b506a26bdbb; checkpoint #1257 (e5aba25). Base c9c233ab6c8107a02e5b4476f37af10e92eeeb53. This branch never changes production pins or workflows.

Objective: full manuscript formalization. This first wave is 12 candidate endpoints, not a complete certification. Separate Challenge and Solution declarations, author-side specification, no independent human review. Challenge placeholders intentional; no solution placeholders. The older #1232 full-row physical terminal is a different route. Its grouped-energy proof is adapted to support-indexed coefficients; other historical certificates are not re-run.

Coverage ledger:
- §2 recurrence (1) and table: exponent_closed, exponent_table.
- §4 Lemma 5: stochastic_row_split; polynomial interpolation/Markov application OPEN.
- §5 deletion (9): frequency_delete, selector_disjoint, primitive_subsupport (support descent, NOT the bounded linear map).
- §6: color_disjoint (exclusion only), norm_recurrence_step (scalar step only). Exact logarithm partition expansion, color probability/counting, localized operator bounds OPEN.
- §7: threshold_card, threshold_energy, fiber_energy, threshold_fiber_budget. Fiber bound and root sum are inputs here. Pure-tensor connected locality, general enumeration and small-degree rank-four rigidity, uniform-character Parseval and probability bridge, root influence bound OPEN. Older zero-circuit decomposition and Markov formalizations are candidate reusable sources.
- Theorems 1,2,10 and Corollaries 3,9,11 remain OPEN. §9 robust Wyner proof not certified by #1228 metadata. Exact finite Python checks are not universal proofs.
- Prior art: Lovitz–Petrov as credited in paper; upstream v4.36.0-rc2 Comparator and pinned Mathlib. No new priority claim.

Acceptance: isolated Ubuntu 22.04, pinned compiler digest, manifest and dependency HEAD verification, native Lake builds, standard kernel replay and sandboxed paranoid Comparator, six explicit acceptance diagnostics. One 60-minute job with bounded comparator time. Results provisional until receipt. No old paper recertification, automatic merge, publication, or production rollout.
