# How many operations generate a record?

NIGHTFALL Research · Determination Under Evolution 19.2 · Supplement 1 · 26 December 2026

The concise answer is on page 1. The unrestricted disproof is on page 2. The finite positive result and its sharp statistical version are on pages 3–4 and 12–13. The original 430-page reader is unmodified. This archive is self-contained for all the replays described here. It includes the paper and its TeX sources, the 478 marginal programs, scope notes for all 36 previously indexed claims, finite checks, 13 Lean lemmas and the research record. No external submission has been made.

## Reproduce

From this directory on a system with Bash, sha256sum and Python 3.10 or later, run

    bash replay.sh

This checks the manifest and runs four standard-library programs. The results should agree with the four logs in evidence. The programs are deterministic. Use a normal Python interpreter with assertions enabled.

    bash replay.sh lean
    bash replay.sh paper
    bash replay.sh all

The Lean run requires Lean 4.36.0 at commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and built Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842, the earlier edition's pin. Use lake env from that installation or put its built libraries and those of its dependencies on LEAN_PATH. The driver has no network step. It prints the axiom reports. There are no project-defined axioms or admitted placeholders.

The paper run uses pdfLaTeX with Latin Modern, microtype, booktabs, tabularx, mathtools, fancyhdr, hyperref and TikZ. The original run used pdfTeX 1.40.26 and Python 3.12.16. The PDF build runs twice in a temporary directory. Byte identity may depend on the TeX distribution. Set PAPER_TO to a new absolute PDF path to retain a copy.

## What was tested

* check_finite.py enumerates the transformation semigroup by closure under appending letters. It counts different kernels before consulting the separate orbit test. It covers all pairs including repetitions through four labels and full labelled generation with and without one extra working label through six labels. It also checks the three compiler identities through 100 and at 512.
* check_square.py reconstructs the 478 eligible regions by two definitions of the six-site target terms. It checks each cyclic routing word in forward wire order and by the action of the adjoint on Pauli supports. The 262,144 support comparisons stand for 134,217,728 Pauli cases by multiplicity. Each site is numbered 0 to 8 in row order. In square_words.csv, masks use bit i for slot i. Execute left to right. R moves slot i to i+1 modulo nine, E discards slot zero and replaces it by the maximally mixed qubit. The final flag marks exactly the six bare strips. The words assume a fresh input for each experiment. To regenerate the table use python3 check_square.py --write on a working copy.
* check_estimates.py realizes all partitions through nine equal cells by unit-Lipschitz piecewise linear targets. Four cells receive a further enumeration of all 256 possible terminal answer vectors against each partition. Values are exact scaled integers.
* check_proofs.py covers finite diagonal tables, dyadic endpoint alignments and nonlinear changes of the output labels on finite staircase approximants. It checks exact pairs for history-dependent linear readings and a singular-fibre control. These calculations exercise proof mechanisms only.
* Flagship_scope.tsv aligns all 36 claim keys in the prior edition with the new results or their limits. None of the references to a final finite label device includes the price of acquiring the initial label.

## Formal proof boundary

| Lean declaration in Observation.lean | Mathematical step |
|---|---|
| read_bit, diagonal, no_reader | Collision test and diagonal against an arbitrary catalogue indexed by the first coordinate. The coding cardinal arithmetic is supplied in prose. |
| loss_persists, two_needed | Powers of one map have nested kernels, including a fixed input encoding. |
| first_loss | A collision persists under postcomposition. The orbit and permutation arguments are written. |
| chain, countable_fails, envelope | Finite telescoping bound, escape from countable domination and the scale implication. |
| replay, nobody_decodes | Equality of an adaptive list of answers and its decoding obstruction. |
| forced_midpoint, exact_partition | The endpoint inequalities at the optimum force the centre and a specified partition. |

The constructions of the compact covers and staircase, infinite-dimensional regular history, all-profile field bounds, finite orbit argument, quantum channel proof and full Lipschitz realization remain written proofs. Neither the code nor the formal lemmas constitute independent peer review. External comparisons are in the paper. No originality clearance is implied.

