# Explicit Oracle-Free Separator Observability — source bundle

NIGHTFALL research continuation, 13 November 2026.

## Source
- `Explicit_Oracle_Free_Separator_Observability.pdf` — 4-page theorem/proof/audit and novelty gates.
- `Explicit_Oracle_Free_Separator_Observability.tex` — editable LaTeX source.
- `explicit_quadratic_observer.py` — finite rational influence/variance/conditional-mean update algorithm.
- `audit_explicit_observer.py` — **separately implemented brute-force finite model oracle**, checks conditional variances and all influence scores against enumeration on all unobserved state combinations.
- `exact_audit_results.txt` — date-local replay count.
- `SHA256SUMS` — byte-level source manifest (not proof of semantic validity).

## Reproduction

```sh
python3 audit_explicit_observer.py
pdflatex -halt-on-error -interaction=nonstopmode Explicit_Oracle_Free_Separator_Observability.tex
pdflatex -halt-on-error -interaction=nonstopmode Explicit_Oracle_Free_Separator_Observability.tex
sha256sum -c SHA256SUMS
```

## Proof/status limits

- The update formulas and exact posterior-risk certificate do not depend on the Q2 premise. They are author-derived from standard finite product ANOVA and double centering.
- The `eta^{-3/2}` worst-case state-read theorem uses the historically pinned finite heterogeneous-product Lean theorem, importing Turturean; no fresh Lean run for the complete algorithmic theorem is represented.
- The stronger `eta^{-1}` state-read theorem **depends on the still uncompiled author-side Q2 inequality**; not a certified independent result.
- State-coordinate reads, rational arithmetic, factor normalization, source-authentication, and verifying the claimed supnorm bound B are distinct invoices.
- A four-page paper, CI smoke test, or exact finite replay is not external non-author mathematical review or priority clearance.
- Related historical approaches include cutset conditioning (Mateescu and Dechter, 2005) and exact Sobol-index algorithms in probabilistic graphical models (Ballester-Ripoll and Leonelli, 2022).
