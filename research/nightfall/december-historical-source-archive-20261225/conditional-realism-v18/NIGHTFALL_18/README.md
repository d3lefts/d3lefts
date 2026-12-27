# Conditional Realism · Determination under evolution

Devin J. Wright · NIGHTFALL Research · 26 December 2026 · version 18

For the nine-page paper, open **Sharp_Time_Compatibility.pdf**. Theorem 1.1 on page 2 supplies the volume-preserving obstruction. Lemma 1.2 on page 3 isolates local continuity and Theorem 1.3 on page 6 gives the compatibility table. In the monograph the same proofs form §19. The small paper keeps only the exact scalar rows and the relevant precedents.

For the whole argument, open **Conditional_Realism_18.pdf**. Pages 1–3 introduce the experiment and the argument. Corollary 26.1 on page 78 gives the combined result for one causal gravitational system. For the automatic continuity question, read §§18–19 and Appendix C. For the prescribed classical limit, see Theorem 16.3 on page 50. All five parts use the same criterion for when an observation determines later observations.

| Part | Central question | Specific result |
|---|---|---|
| I. Records and history | What must be remembered for prediction and lost for agreement? | Predictive refinement, order coarsening, support geometry, current observability, cancellation and finite quantum clocks. |
| II. Clocks and gravity | Can a length reading reveal the order of earlier motions? | A common continuation recovers the bracket in the stated response class. Independent matter and metric regularity enter the gravity theorem. A causal fluid supplies actual short-time graphs. Curvature recovery is a separate experiment. |
| III. The continuum algebra | Does a product on abstract symbols respect the relations among actual functions? | Partial diagonals establish PBW descent on open smooth field domains. A faithful ordered formal state can have a prescribed compactly supported classical probability, including a point mass. |
| IV. Positivity at one time | Which observables can be represented together at fixed nonzero Planck parameter? | The clocks and spatial momenta have a faithful numerical state. The full sharp-time algebra fails the positive extension test. One exact wave action suffices with localized volume-preserving spatial motion and the CCR in dimension at least two. Each row has positive models alone and they coexist on the circle. |
| V. Physical transport and tests | Does changing a presentation implement a physical reading change? | A derivative criterion, complete cylindrical slices, a conditional BV result and tests with specified noise and population assumptions. |

The formal state is ordered by the leading series coefficient. Its construction requires no convergent numerical evaluation. The no-state theorems require the indicated simultaneous sharp-time actions and finite moments on all words. They do not identify the extra scalar wave action with the nonlinear material Hamiltonian. The finite-window model in §20 is a free-field calculation. The time-slice statement in §23 is conditional on its analytic and algebraic inputs. This material is a research manuscript for independent review.

## Build and replay

Run the following commands in this directory after extracting the ZIP. A POSIX-like system with Bash, coreutils, Python 3.12 and standard build tools is suitable. Use an isolated Python environment. The versions in logs/environment.txt describe the reference run.

```bash
sha256sum --check --quiet SHA256SUMS
python3 -m pip install -r requirements.txt
bash replay.sh --core
bash replay.sh --pdf
bash replay.sh --full
bash replay.sh --lean
```

- The top-level SHA256SUMS covers both PDFs, source, results and all supporting files except itself. The replay script validates it on each invocation.
- The core tests compare analytic identities with exact finite computations and include deliberately broken controls. They also inspect the stored Lean receipts. The core command alone does not compile Lean.
- The two TeX entry points are Conditional_Realism_18.tex and Sharp_Time_Compatibility.tex. They use the same proof files, tex/wave.tex and tex/wavecontrols.tex. Use pdfLaTeX with the packages named in tex/house.tex, including TikZ, titlesec and the indicated fonts. Three passes build both PDFs in build/. Byte identity can depend on the TeX installation. Source files under review/legacy/ record old entry points only.
- The full command runs the inherited independent formulations and the nine default Python programs. It requires CVXPY and can take substantially longer than the core. A successful default run reports 249 checks. The optional commands `bash replay.sh --fine` and `bash replay.sh --figures` run the high-resolution test and legacy figure script in temporary directories.
- For live kernel checking install elan. The pinned Lean 4.36.0 project uses Mathlib. The first run may fetch the toolchain, dependencies and cache. With a preconfigured matching Lean binary and LEAN_PATH, use `bash replay.sh --lean-direct`. Both routes compile six files. Accompanying logs document standard-axiom dependencies for 101 selected declarations.
- For the optional link audit install PyMuPDF and run `python3 review/proofcopy.py`. A rebuilt PDF can be passed as an argument. This checks internal destinations and section coverage. External URLs are bibliographic pointers.

## Verification boundaries

The 249 checks comprise 24 orders, 17 clocks, 33 laws, 25 structure, 19 sector, 11 information, 45 classical, 34 quantum and 41 spacetime checks. These counts exclude the newer core checks. The full default run is inherited from the unchanged version 17 verification programs. The new core checks and the live Lean runs were executed for this version. See review/Revision_18.md for the scope of each. Numerical controls and symbolic identities cannot prove a PDE existence theorem, positivity on all words or a statement about an infinite-dimensional algebra.

None of Theorems 1.1, 6.5, 7.1, 11.1, 13.5 or 14.3 of version 12 is formalized in full in Lean. The headline results of version 18 likewise have written proofs. Appendix D maps specific substeps to Lean. The file review/Lean_inventory.tsv lists every declaration, source line, receipt and axiom set. The inventory comprises 72 earlier lemmas, 3 clock-pair results, 6 continuum substeps, 8 local-continuity results, 7 links between the parts and 5 spatial and wave lemmas. The prescribed-probability theorem has exact finite controls and a written proof. No complete field-theory formalization or external sign-off is implied.

## Supporting records

- review/Revision_18.md explains the assessment, added arguments, precedents and control results.
- review/Sources.md maps prior numbering and the handoffs to this volume. review/Inputs.sha256 is a provenance record for separately held sources.
- review/Repository.tsv pins the inspected repository files. review/Portfolio.md relates the earlier thirteen-item catalogue to the volume.
- review/Priority.md distinguishes the specific theorem comparisons from established inputs. review/Discovery_graph.tsv records the mechanism and scope of each transfer.
- review/Research_log.md preserves the test designs, the failed coverage check, its repair and the remaining specialist review questions.
- logs/ contains the current kernel and core checks alongside the earlier full-suite receipt. Historical receipts in logs16/ and earlier notes in review/legacy/, review/third/ and review/pbw/ use their original numbering. Only the top-level manifest governs this package.

The author and AI-assisted research contributions are credited in Appendix D. No publication, priority adjudication or repository write is part of this private edition.
