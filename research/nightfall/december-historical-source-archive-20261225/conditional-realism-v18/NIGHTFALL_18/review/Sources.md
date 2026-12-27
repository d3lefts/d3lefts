# Sources and changes for volume 17

**Archive note.** This document records the version 17 baseline. Read Revision_18.md for the subsequent changes to §§9, 15, 17 and 19 and their verification.

26 December 2026 · Devin J. Wright · NIGHTFALL

## Reading the evidence

This edition takes the author's material and finite-sector proofs, the version 16 manuscript, the quantum-records companion, both sharp-time notes, the subsequent one-generator argument and the earlier monographs as a common research record. The accompanying priority assessment is a guide to comparisons. It supplies no premise of any proof. The manuscript is intended for independent specialist review. The replay results concern the stated code and declarations.

[Repository snapshot](https://github.com/d3lefts/d3lefts/tree/9b90e212fa8d9795ed82fd2741eca5b2bdeb418e) was read at commit `9b90e212fa8d9795ed82fd2741eca5b2bdeb418e`. Repository.tsv lists the exact files and their blob IDs. Portfolio.md maps the thirteen items of the earlier catalogue to the questions they motivate. The structural sources supply results on observation, edit budgets, phase and the recovery of currents. Separate application papers remain sources in their own right. No repository change is part of this edition.

Inputs.sha256 records fourteen source files used for provenance, including the archived curvature package inside the December 25 verification bundle. This is an inventory of separately held inputs. The root SHA256SUMS covers the independently usable deliverable. Neither prior private archives nor a live connection to a repository are needed to run the Python scripts with the listed dependencies installed.

## Correspondence of arguments

| Source | Integrated location | Mathematical role |
|---|---|---|
| A Structural Theory of Recoverability and the observation-unification statement | §1, Theorem 1.1 | Distinguish the least predictive refinement from the finest coarsening that forgets order. |
| The Calculus of Structure, The Geometry of Statistics and Real Conditions | §2 | Point certificates, transitions, tensor powers, erasure fibres and phase determination. The coincidence of two thresholds is proved for the stated family. |
| Conditional Realization and The Calculus of Physical Reality | §§1–3 | Preparations, the finite cone assumptions, current recovery, traffic and histories. The composition assumptions are explicit. |
| Determination Under Evolution and technical companion | §§1–3 and 13 | The three laws of predictive recovery, current determination and cancellation. The corner construction and its two rational checks are restored. |
| Quantum Records and the exact measurement controls | §§4 and 21–25 | Equal-total clock words, the record on which they agree, the derivative criterion, cylindrical transport, conditional time-slice result and restricted response tests. |
| Conditional Realism 16, Theorems 1.1 and 2.1–2.2 | Theorems 5.1, 6.1–6.2 | Continued lengths identify the actual bracket under the local response model. The count is of profile pairs. |
| Version 16, §§3–7 and its regularity appendix | §§7–12 and Appendices A–B | Metric reconstruction, reference constraints, gravity, constitutive inversion, local histories, ideal clocks and the extra phase variables of a fourth-order theory. |
| Causal non-dust module and exact finite orbit module | §§11 and 14 | Causal strict cone, local graph evolution, minimal symplectic sectors, restriction of the momentum law and its finite obstruction. |
| Third handoff and v16 Theorem 8.5 | §14, especially Theorem 14.6 | Compatible bracket, material tilt jets, control of spacelike contractions. The PBW existence route is separate. |
| Algebraic continuum handoff, Sharp-Time Quantization and v16 §9 | Theorem 15.1, Lemma 15.4 | The partial-diagonal argument identifies the full multiplication kernel and enables PBW descent on smooth domains. |
| Version 16 Theorem 10.1 and the analytic construction | §16 | Compact averages, a single faithful formal state and a centred state on the analytic germ algebra. The prescribed classical measure proof is added in this edition. |
| Continuity from Positivity, v16 Theorem 10.2 and the fifth handoff | §§17–18 and Appendix C | A numerical positive subalgebra, local continuity, the common-order argument and its precise field assumptions. |
| One Sharp-Time Generator | Theorem 19.1 | One wave action suffices with the spatial row in dimension at least two. The generator is additional to the material clock. |
| Consolidated comparisons | §§20, 26 | A time-window calculation with a positive free-field model and a singular limit. Corollary 26.1 puts the two positive realizations and the extension obstruction on the same material branch. |

## What changed after the version 12 report

The actual flow statement now names its graph and homotopy domain. The canonical reduction retains the shift and gives an action with pressure. The rigidity theorem specifies an open jet class, with a separate second-order regularity argument. The two sorts of transport have distinct definitions. The conditional BV implication and the flat-space noise test each retain their additional premises. The spatial cutoff comparison in verify/quantum.py uses exact counts on an inversion-invariant finite set and a broken-symmetry control. Appendix D separates the scope of symbolic, numerical, kernel and written arguments.

The old number labels in verify/, review/third/, review/legacy/ and logs16/ are historical. Old TeX entry points in review/legacy/ record the prior assembly and are not build targets. The sole current entry point is Conditional_Realism_17.tex.
