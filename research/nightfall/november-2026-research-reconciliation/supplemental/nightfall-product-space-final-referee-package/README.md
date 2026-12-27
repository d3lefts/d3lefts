# Bias-independent influence bounds on product spaces

**NIGHTFALL Constellation | Single-paper referee release candidate | 10 November 2026**

The package contains **one principal mathematical paper** and **exactly two standalone technical audit dossiers**. The paper is a preprint for final specialist review, not a declaration of externally certified originality or correctness. No submission, online publication, formal verification, or human referee review is asserted.

## Principal paper

- `Wright_Product_Space_Influence_Final.pdf` — compiled 21-page mathematical paper.
- `Wright_Product_Space_Influence_Final.tex` — editable LaTeX source. Compile with `pdflatex` twice or `latexmk -pdf`.

The headline candidate transfer bound is

`max_i I_i(f) >= [(8/5)^(3/2) sqrt(15)]/[125 (4 - 2 sqrt(3)) pi^4] * Var(f)^(5/2) / d^6`

for `|f| <= 1`, interaction degree at most `d`, arbitrary independent product laws, and conditional-variance influence. Exponents come from Turturean's Boolean-cube theorem. The candidate scope extension uses two mechanisms isolated below. The paper also states a monotone refinement, an inherited-mechanism `Var(g)/d^3` bound for two-valued outputs, query consequences, and a sharp elementary degree-one special case (no originality claim for the latter).

## Companion A — weighted two-draw transfer

- `companion_A_two_draw/Audit_A_Two_Draw_Transfer.pdf` — standalone proof reconstruction, imported input, edge/normalization audit, limits.
- `companion_A_two_draw/Audit_A_Two_Draw_Transfer.tex` — editable LaTeX.
- `companion_A_two_draw/check_exact.py` — *independently executable* Python standard-library exact rational tester.
- `companion_A_two_draw/result.json` — frozen output: 552 finite configurations, 7,588 positively directed crossing pairs, 2 sharp dictator equality cases, zero violations.

`python3 companion_A_two_draw/check_exact.py`

## Companion B — competing-symbol certificate selectors

- `companion_B_selectors/Audit_B_Competing_Symbol_Certificates.pdf` — standalone Chebyshev/LP reconstruction, critical algebraic and degree gates, limits.
- `companion_B_selectors/Audit_B_Competing_Symbol_Certificates.tex` — editable LaTeX.
- `companion_B_selectors/check_exact.py` — *independently executable* Python standard-library exact rational tester.
- `companion_B_selectors/result.json` — frozen output: 32 auxiliary vertices, 8 conflicting-selector states, exact simplex and degree tests, zero failures.

`python3 companion_B_selectors/check_exact.py`

**What “independently auditable” means:** Each dossier is standalone in its statements, dependencies, reproduction instructions and reviewer questions. Each Python script was written for this release rather than copied from the predecessor test harness. The dossiers have not been independently approved by a non-author specialist. Passing finite tests does not establish the universal lemma.

## Provenance and review

- `provenance/CLAIM_LEDGER.md` — proof dependencies, precise novelty/status boundaries and next audits.
- `provenance/REVIEW_PROTOCOL.md` — external referee instructions and fail-fast tests.
- `provenance/PRIOR_ART.md` — sources checked, dates, outstanding full-text comparisons.
- `provenance/CHANGELOG.md` — predecessor-to-release changes.
- `provenance/legacy_checks/` — scripts, outputs and review notes from the supplied v6.1 predecessor (preserved as archived evidence, not presented as independently reproduced in this release).
- `provenance/PREDECESSOR_SHA256SUMS_v6_1.txt` — checksum list shipped with the predecessor.
- `provenance/INPUT_HASHES.txt` — SHA-256 hashes for the supplied source uploads.
- `SHA256SUMS` — manifest of every final release file other than the manifest itself.

## Reproduction

```bash
python3 companion_A_two_draw/check_exact.py
python3 companion_B_selectors/check_exact.py
pdflatex -interaction=nonstopmode Wright_Product_Space_Influence_Final.tex
pdflatex -interaction=nonstopmode Wright_Product_Space_Influence_Final.tex
```

Only Python 3's standard library is used by the two new exact checkers. Other archived scripts may require SciPy, NumPy or longer runtimes, as indicated by their source.

## Priority and credit

Main imported mathematical inputs: David Turturean (2026), weighted antipodal inequality and weight removal; Yuval Filmus, Hamed Hatami, Nathan Keller, and Noam Lifshitz (2016), pointwise degree sensitivity. Related: Girish, Mittal, Nehoran, and Raz (2026), biased-product and slice equivalences; O'Donnell, Saks, Schramm, and Servedio (2005), decision-tree influence. The sixth-power quantum simulation line has separate prior art by Huffstutler, Miloschewsky, and Podder (2026). See paper bibliography.

Human authorial approval is required before public submission or distribution under an authorship claim. All product-space proof arguments remain provisional pending independent human review or formal checking.
