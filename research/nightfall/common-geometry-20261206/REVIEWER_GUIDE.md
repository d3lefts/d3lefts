# A Common Geometry — version 1.1
December 6, 2026 | Devin J. Wright | Independent review packet

## Scope and changes from the last V1 checkpoint
- AI disclosure moved inside the abstract; version identifier in the title-page date.
- Section 7 explicitly converts the signed Ward weights to the sign convention in equation (7) of Hekkelman–van Nuland–Reimann (2026).
- Separates the two conjectures in Remark 38, with an upper-bound non-sharpness example from Remark 35. No extension of the graph sector is claimed.
- Adds the generalized Kontsevich prior-art comparison, citing specific definitions and loop equations. This is a targeted comparison, not exhaustive priority clearance.
- Provides fresh replay logs and hashes for both existing checkers. All mathematical theorem statements retain their prior scope.

## Reproduce
From the extracted directory, with Python 3 (standard library only) and a TeX Live installation with AMS, geometry, microtype, lmodern and hyperref:

```sh
sha256sum -c SHA256SUMS.txt
python common_geometry_weighted_check.py
python common_geometry_singular_check.py
latexmk -pdf -interaction=nonstopmode -halt-on-error A_Common_Geometry_v1.1.tex
```
The source was compiled with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian); the checkers were replayed with Python 3.13.5. Rebuilding may change PDF metadata and bytes; the manifest identifies the delivered files, not every future build. Do not run Python with `-O`, which disables assertions.

## Expected results
- Weighted checker: 343 exact reciprocal checks, including 127 with a zero of h; 1,000 seeded exact product telescoping checks. The polynomial h is an algebraic test case, not a decaying spectral action model.
- Singular checker: 1,750 labelled parent maps; 40,768 corner and 22,092 edge insertion/stratum checks, 52,246 of these with nonempty singular subsets. The 52,246 is a subset, not additional tests.
- Total 64,203 checks. These are author-side finite controls, not an independent proof review or a verification of all diagram weights for the physical effective action.

## Suggested independent review
1. Sections 2–5: frame identifiability, charge/flux quantization, heat-kernel normalization, variational signs and the distinction between marked observables and the unmarked spectrum.
2. Section 6: multiscale extrapolation remainder and noise constants.
3. Section 7: check the boundary-argument order when a vertex recurs; verify the deletion inverse, bridge exclusion, rooting and multiplicities; compare signed and unsigned conventions. Confirm the definitions and hypotheses of the five singular graph statistics in Theorem 33 of the external paper. Test the distinction between maxima within the specified class and unrestricted maxima, and between upper exponents and actual growth.
4. Section 8: fixed-volume normalization, monopole-spectrum cross-check, counterterm reductions and selector stability; test the limits of the Euclidean example.
5. Priority: compare the exact scoped identities, especially the power-counting projection, against the one-loop Ward literature and generalized Kontsevich graph generating series. No claim of comprehensive clearance is made.

Primary external references: https://doi.org/10.1007/s00220-026-05691-5 (equation 7, Theorems 25 and 33, Remarks 35 and 38); https://arxiv.org/abs/2209.10094 (one-loop signed edge conventions); https://doi.org/10.1007/s00029-025-01081-2 (Definitions 2.9, 2.11, 2.13, 2.15 and Lemmas 3.23–3.24).

## Certification status
Author-side derivations and finite replay only. Independent peer review and Lean certification have not been completed. Unrestricted graph classification, inclusion of singular maximizers in regular maximizers, mixed external labels, and general sharpness of the singular upper bound are not claimed. Historical handoff counts are not fresh replay evidence. Nothing has been submitted or published by this revision.
