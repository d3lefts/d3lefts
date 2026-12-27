# CSP v7.0 — disposition of v6 reviews

Final integrated preprint prepared 26 November 2026. The v6 PDF was supplied, but the v6 LaTeX and csp_v6_checks.py were not. The detailed v4 LaTeX source and its six inherited checkers were recovered from the v4 bundle; the v6 sections on equilibrium and fluctuations were reconstructed and expanded from the supplied v6 PDF. All claim families are retained. The revised numbering differs from v6.

## Claude's ten items
1. v6 Thm 12.5(c): Section 15, cutoff oscillator entropy benchmark, now assumes finitely many angular sectors. Includes partition function and relative-entropy proof, zero-occupation endpoint and explicit unbounded-entropy construction at fixed positive occupation without cutoff. All benchmark ratios require retained modes; f and g require cutoff >=2.
2. Eq. (3): Section 15, area covariance with explicit units: b_l is covariance strength of normalized area density; c_l is dimensionless covariance strength of total weighted area divided by 4G hbar. Ratio and 2 pi nu law preserved.
3. v6 Thm 7.1: Section 8 defines unnormalized weighted areas and means, bound constants, and explicitly gives normalized alternative with 1/(4 pi).
4. v6 Thm 9.2: Section 10 and scalar recovery corollary require separate calibrated corner correspondence to measure Lambda.
5. Off-shell expansion: Section 12 defines D as the squared Weyl optical matrix norm, not the full tidal norm.
6. v6 Prop 11.3: Section 14 restricts the fixed-area P2 law to the specified degree-0-and-2 g family and nonzero quadrupole variance.
7. v6 Model 12.1: Section 15 uses [Xu,Xv]=-i sigma, [Z,Tq]=-i sigma/2, annihilator a=(Z-iTq)/sqrt(sigma). Under Tq -> iTq, Xu_E=sqrt(sigma) a†, Xv_E=-sqrt(sigma) a. The original VZ v1 Eqs. 30,32,33 give this ordered contraction, but Eq.31 cannot have its printed sign simultaneously with the negative Green function of Eq.47 and this ordering. Eqs.55–56 use the positive magnitude. No assertion of full sign equivalence. The model is explicitly stipulated; the actual modular operator is distinguished from the auxiliary -N.
8. v6 Thm 10.1: Section 13 spells out the reference-subtracted weighted geometric condition and limits it to uncompensated fourth-order stationarity.
9. v6 Prop 2.2: Section 2 explicitly assumes single-algebra full composition and state pullback closure, and proves well-definedness and contraction on the quotient.
10. HKM original 1976 reference added.

## Gemini's review
- Family of observables, not a single generator; normalization and notation guide; expanded proof structure and single-page contents.
- Phase error explicitly takes imaginary part and optimizes with derivative. Scalar shifts are distinguished from anchored relative response.
- Detailed nine-direction inverse, sharp row norms, explicit finite 20-row design and exact elimination algorithm. Machine-readable matrices and both inverses included; verified in both multiplication orders.
- Normal-coordinate corner expansion includes scaled implicit-function argument, regular smooth cut, variable affine endpoint and Jacobi pullback.
- General fixed-volume coefficient is credited to Wang Eqs.16–17; invariant linear ansatz and exact controls included. Wang Eq.48 and D²=4E² also checked in source v2, and HKM bibliography checked.
- Regular boost obstruction now proved using bounded Weyl unitaries and continuity, rather than formal KMS analytic continuation of unbounded operators. Distinction from Euclidean auxiliary generator made explicit.
- Pure radial shockwave readout makes both transverse metric and angular-label perturbations zero explicit model assumptions, not consequences of a velocity kick. Linear Gaussian area is not an exactly positive area observable; nonlinear completion remains open.
- Entropy-equilibrium link is conditional, including matter first-law and differentiable correspondence. Joint constrained entropy principle remains conjectural: energy variation and bulk entropy terms may prevent either reduction.

## Replay and limitations
Seven suites run locally; all exited successfully. Six inherited suites and new check_v7.py are supplied. Curvature matrices and exact inverse norms were recomputed from the Fraction construction and verified using SymPy. Wang's published source coefficient and VZ's convention were revisited; Pohl–Li–Boche's 16-direction transfer is inherited from the previous literature review, not a newly executed reconstruction or independent priority clearance. No physical simulation, fresh non-author review of v7, Lean certificate, repository modification, or publication submission. Earlier reviewers' reported results are credited to their actual versions. The mathematical and physical scope remains in the manuscript ledger.
