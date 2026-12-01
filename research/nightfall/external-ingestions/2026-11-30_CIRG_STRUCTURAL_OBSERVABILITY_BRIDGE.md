# CIRG connection to Nightfall: structural observability, not cryptanalysis
Version 1.0 | 2026-11-30 | Synthesis and elementary candidate bridge

## External evidence and scope
CIRG, https://cirg.org/statements/1/, footnotes 1 and 3: the reported structured-lattice result has a complexity improvement in one parameter-growth regime, not an across-the-board improvement. Its proof is not audited here. No reduction from any Nightfall theorem to the reported lattice algorithm, no claim about deployed systems, and no attack development.

## Recovered internal anchors
- Paper VI tensor representation terminal: https://github.com/d3lefts/d3lefts/pull/1212 (different sufficient representation budgets, not intrinsic query lower bound).
- Papers I and V: common information and additive fiber multiplicity are different structural proxies for bounded-degree simulation.
- Tensor-character manuscript: separate depth, local dimension, degree, rank and multiplicity.
- Quotient observability source: research/nightfall/2026-11-task-distinction-engineering/quotient-observability/Task_Relevant_Quotient_Observability.tex, Theorem 1 and matched adaptive-read frontier. Uniform finite-field latent state, independent exogenous additive noise, fixed coordinate-read interface; exact quotient posterior. This is the strongest direct internal anchor.
- Paper IV: finite-field rank/phase decomposition; distinct measurement interface, no direct reduction asserted.
- Paper II: independence baseline.

## Elementary bridge for benign sensing and simulation
Let G be a finite abelian group, X uniform, H a subgroup, Y=X+H a noiseless quotient observation, and f:G->C a square-integrable task. Characters form an orthonormal basis under the uniform measure. Let H^perp be characters trivial on H. Coset averaging gives E[f(X)|Y]=sum_{chi in H^perp} fhat(chi) chi(X). Indeed averaging a character over H is one if trivial there and zero otherwise, by translation invariance. Parseval and the conditional-expectation projection theorem give minimum squared prediction risk sum_{chi not in H^perp}|fhat(chi)|^2, over all predictors of Y. This is standard elementary Fourier projection, not a novel theorem. It expresses task-dependent information loss exactly for a noiseless quotient and uniform prior; it says nothing about time complexity or acquisition cost.

A useful bridge to the character-oracle work is that one needs both (1) retained task spectral energy and (2) charged access to a representation or its relevant observables. Multiplicity measures in Papers V/VI constrain estimation in specific oracle models; they do not automatically bound the loss above or the cost of computing the quotient. Noisy, nonlinear, nonuniform or adaptive interfaces require separate analysis.

## Research contract
Objective: characterize resource/accuracy frontiers for structured benign sensing and bounded-degree simulation, not lattice cryptanalysis. Feasible set: explicitly specified finite-group or tensor observation model with charged observation and computation. Baseline: existing quotient posterior, Fourier orthogonality, Paper VI representation obstruction. Gap: a uniform structural theorem that joins task-spectral retention, accessible representation cost and additive-fiber estimation, with matched-interface converse. Significance threshold: a strict provable improvement over existing simulation bound or a matching new lower bound, beyond standard Fourier projection. Cheapest next test: compare exact retained spectral energy and charged query counts for synthetic sensor tasks on small finite groups and tensor sources, with two independent implementations (direct conditional tables versus Fourier projection); include a case with equal ambient dimension and unequal task risk. Stop after pilot if no new bound or obstruction emerges. No experiments or independent audits performed for this note; no formalization request, no publication, no security-sensitive application.

## Discovery graph edge
Task quotient -> conditional-expectation projection -> retained character spectrum -> exact approximation risk -> representation-access cost + fiber estimator -> candidate matched-interface complexity frontier. CIRG supplies an external motivation for parameter-sensitive structural analysis only; it is not a mathematical dependency.
