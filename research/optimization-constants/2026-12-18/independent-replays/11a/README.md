# Independent AI-assisted Lean replay of Tao table row 11a

Original mathematical proof and Lean formalization: Tejasvi Singh Tomar,
The L1 Poincare constant of the Hamming cube. Sources:
- https://github.com/tejasvi/hamming-cube-poincare/tree/3acfd50db9c0bde9f3f80f08f254236f07416782
- https://doi.org/10.5281/zenodo.23715900
- https://github.com/teorth/optimizationproblems/pull/338
- https://github.com/teorth/optimizationproblems/blob/main/constants/11a.md

This is an independent build-and-statement check, not a new proof.
It is not a replay of the untouched umbrella-import checkout. Disk
limitations required replacing import Mathlib in two source headers
with explicit Mathlib module imports. verify_source.py checks the
actual tracked worktree against the pinned author revision: exactly
those two files differ, and only their Mathlib import lines differ.
Defs.lean, Main.lean, LB3.lean and Axioms.lean are byte-identical.
No proof body or theorem declaration is edited. The patch is included.

The exact toolchain is Lean 4.35.0-rc3 (compiler revision
470d5ce1400764999581fd26d5d72b00d990b0f4) and Mathlib revision
c55e6e786f49471c72fbddbec5415808896aec1e. Official Mathlib dependency
artifacts are cached, not rebuilt from source. The author project proof
modules are built from source by lake build Poincare11b. Axioms.lean
is the author's top-level audit, and TaoStatement.lean independently
states the target using the cardinality-normalized mean, literal
coordinate flip and sum of absolute-value squares. Boolean signs are
identified as false→−1 and true→+1. The declared inequality holds for
every natural dimension and all real-valued functions; the case n=0 is
extra and imposes no condition on the constant (both sides are zero).

We did not rebuild all Mathlib dependencies from source, run the
separate older 71/50 project, or re-prove the analytic statements outside
Lean. This evidence is AI-assisted and awaits Devin's personal review;
it is not a request to remove the table's asterisk automatically.

To reproduce with Git, Python 3, Lean/Elan, and sufficient disk:
    sha256sum -c SHA256SUMS
    bash replay.sh /path/to/new-checkout
No external publication or GitHub modifications were made.

Both author entries and the independent literal table statement checked.
Their transitive axiom audit lists only propext, Classical.choice and
Quot.sound. The author build log is separated from the standalone table
check; the Lake job count includes cached dependencies. Some author
modules were retained from earlier fresh-source import narrowing rounds
in this same worktree; no author theorem artifact came from an external
cache. The successful upper, lower and final equality entry modules
were built in the final source round.
