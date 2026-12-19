# Flagship v0.3 — verification branch checkpoint
AI-assisted NIGHTFALL work (Devin Wright and team). Not a publication or a claim of new independent human verification. Exact input pins in PINS.txt. Dot's supplied v0.2 source is preserved in dot/lean. The original authors of the external proof are Alpöge et al. with Claude; the pinned rewrite is Luke Sernau with Claude.

## Completed locally
- Dot's 14-module suite, fresh replay on Lean 4.37.0 + Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. The 21 audited declarations have only standard axioms. The mutated residue statement failed elaboration.
- FiniteClassification.lean, 8 checked declarations; standard axiom audit; false witness statement rejected. Its noncancellation and signature-realization assumptions are explicit.
- Python checker: 255 exact SNF/exclusion controls and the expected signature counts. This is not an arithmetic kernel proof.

## Pending
- ArithmeticHeightBridge.lean is a proof candidate at the external v4.36 pin. It tries to discharge the height/noncancellation obligation via matrix height, torsion entries and the actual PowerSum theorem.
- RHClosure.lean is a proof candidate importing Theorems.Riemann and the local lift endpoint, with no RH argument. Dot's 4.37 files must also compile at 4.36. The port and imported theorem audit are separate gates. Full global analytic continuation and general certificate complexity are not claimed.
- Realization via SNF, full support construction, precise manuscript semantics and independent mathematical review remain separate obligations. No sorry, replacement axiom, or stub may be used to close a gate.

The workflow runs on a dedicated verification branch only; no merge to main.

## Later local checkpoint: both toolchains verified
All 14 unmodified Dot modules and the 8 finite-structural core declarations also compile under Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (PORT436.log). The compiler mismatch is resolved. MathlibHeightCore.lean contains 3 further verified declarations giving the relative log-height grouping inequality. ArithmeticHeightBridge_v2.lean is a candidate using that checked result; the absolute-normalization/import application remains to be checked against the actual external source. The remote workflow was corrected to set ELAN_TOOLCHAIN explicitly. The long external composition job runs at preceding commit 20a7b6865591cedeee6e4d5dcb9e388242dafe18 and may report candidate errors; this checkpoint doesn't alter its job inputs. Local external build was stopped in favor of the dedicated remote job. 
