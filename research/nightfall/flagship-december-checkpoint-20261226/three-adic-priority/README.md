# NIGHTFALL · Three-adic composition

**Priority review and reproducibility bundle · version 1 · 26 December 2026**

Open NIGHTFALL_3adic_Priority.pdf for the verdict. The object of review is the second proof supplement to Determination Under Evolution 19.2. The original supplement and its research package remain unchanged. No external submission has been made.

## What belongs to which version

* The original research draft contains the specific phase (-3+4i)/5, optimal worst-case call counts 5, 7 and 10, deterministic stream threshold 1/2, randomized bounds 1/340 and 1/4, and the finite-register and extended-system theorems. The original PDF is inside the snapshot in baseline.
* The review adds the phase-dependent two-stream optimum, the all-unit-phase reset certificate, new randomized bounds, and a finite-order example with a sufficient condition for single-qubit universality. The mathematical arguments are on pages 4–7. They have not been independently peer reviewed. No precedence is claimed for these additions.
* The scope is a controller, a two-outcome quantum instrument with its own ready detector and addressable wires. An ideal numerical operation is a model assumption. The original experiment does not certify hardware or show a fundamental law assigning three primitives to all observations.

## Replay

Extract the outer ZIP. From its root, on a Unix system with Bash, coreutils, g++ and Python 3 with SymPy, run

```bash
bash run.sh
```

The default checks file hashes, builds the two polynomial traversals, checks symbolic identities and verifies the rational endpoints of both error bounds by integer powers. The endpoint test forms large integers and can take tens of seconds. All checks compare results with files under evidence. The second modular run changes the prime and the image of i while keeping the traversal code. It tests reduction sensitivity and is not a separate implementation.

Optional modes can be combined.

| Command | Requirements | Action |
| --- | --- | --- |
| `bash run.sh paper` | pdfLaTeX, Latin Modern, TikZ, microtype, standard LaTeX packages | Rebuild the 11-page literature review twice in temporary storage. |
| `bash run.sh original` | unzip, a C++17 compiler, Python, SymPy and Node.js | Rerun the archived single-phase core tests. |
| `bash run.sh lean` | unzip, Lean 4.36.0 with Mathlib on LEAN_PATH and the TeX packages above | Replay the original 11 Lean statements and rebuild the 15-page supplement. |

The test environment used g++ 14.2.0 on x86-64, Python 3.12.16, SymPy 1.14.0 and Lean 4.36.0. The original archive documents further viewer tests. Those additional viewer and engine modes were outside this literature review. The printed Lean axioms pertain only to the original named statements. They give no machine proof of the new exhaustive traversal, the coding inequalities or the full synthesis theorem.

## Contents

* Protocol.md records the initial comparison and decision rules. Review_log.md records the tests, counterchecks and limitations.
* searches.tsv stores 141 search strings. The unit is a query string, including related variants. It is not a count of papers or independent databases. Sources.tsv gives the 26 numbered entries, their URLs and the use made of each. Pages 10–11 of the report include the references and extra links.
* report contains editable TeX. checks contains the polynomial lower bound, an alternative tensor implementation for the upper bounds and identities, and the endpoint test. evidence stores the transcripts. No compiler or binary is needed from the original development machine.
* baseline contains the exact saved source ZIP, with its own SHA256SUMS inside. To inspect the original PDF, expand that ZIP. Inputs and outputs for this review are bound by the outer SHA256SUMS.

Prepared with AI assistance for NIGHTFALL Research. This is a dated technical comparison, with no external referee or institutional endorsement. Original sources retain their own attribution. No third-party article corpus is redistributed.
