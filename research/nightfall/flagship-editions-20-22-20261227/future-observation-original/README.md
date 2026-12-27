# The Price of a Future Observation

Research note 1 for Determination under Evolution 19.2 · 26 December 2026

Start with the PDF. Pages 2 and 10 give the common decision rule. Pages 3–5 concern approximating the target T. Pages 6–10 concern exact or high-accuracy prediction of a specified Pauli sum, with the original estimator L as an example. Page 11 treats a different, unrestricted channel family. The proofs assume a fixed purchase before the program is named.

## Replay

Use Python 3.10 or later. The primary checks need only the standard library. From the unzipped folder with a POSIX shell, run

    sh run.sh

This verifies SHA256SUMS, runs the four primary scripts, and compares their logs with the saved results. Each script can also be run directly.

| Script | Role |
| --- | --- |
| verify.py | Rebuilds all 478 regions from even row and column parity. Checks 128 static optima, the four rational upper witnesses and the lower pair, all 19,200 principal minors, all 3,888 positive and 74 negative menu cases. |
| covers.py | Classifies reports by sets of sites, constructs covers and checks the counts used in the proofs for erasures and arbitrary replacements. |
| messages.py | Interpolates the three phase coefficients of every program in the Pauli basis by integer operations. Checks the analytic bound for all 2,628 pairs and every unit phase. |
| negative.py | Tests rejection of an oversized coefficient, a readable lower-bound term, a nonpositive envelope and a missing case. |

With NumPy installed, run the second implementations and regenerate a candidate with

    sh run.sh full

The additional stages are

    OPENBLAS_NUM_THREADS=1 python3 crosscheck.py
    OPENBLAS_NUM_THREADS=1 python3 basis_pairs.py
    OPENBLAS_NUM_THREADS=1 python3 generate.py > fresh.json
    python3 verify.py fresh.json

The first uses full 512 by 512 matrices at three phases for the upper bounds and the reference phase for the lower pair. Its tolerance is 2e-12. The second represents the rectangles by basis bit flips, computes the phase dependence directly and compares every call with three orbit representatives, including identity. It uses NumPy for bounded integer-valued arrays. These checks share the mathematical problem and the first one reads the same witnesses. They do not import the primary checker. This is a cross-check by separate implementations in one research process. It is not external peer review.

The search code uses floating point iterations and a rational seed, tight.json, for the saturated case. It can vary across environments. The exact primary verifier decides whether a supplied witness works. It never uses NumPy or the generator. A matching digest for a regenerated candidate is unnecessary.

## Witness format

Paper sites 1 through 9 correspond to bits 0 through 8. The first port is bit 0. A second port q is a zero-based index. An extra value -1 means no extra site. Each term [m,a,b,h] means h times Pauli a on bit 0, Pauli b on bit q, X on each spectator indicated in m, and identity elsewhere. The four indices 0,1,2,3 mean I,X,Y,Z. The active bits must be absent from m.

For the upper cases take the sum G of these terms. The denominator of the predictor is 18 times the case scale. The lower terms form K for q=4. The envelope maps a spectator sign mask to the 16 row-major entries of C in the block, each entry an integer pair [real,imaginary]. The sign is negative where the spectator bit is set. The active ordering is 00,01,10,11. Neither the candidate search nor the discovery of a saturating eigenspace is a premise in the proof.

## Files and provenance

- The paper folder contains the complete LaTeX source. With pdfLaTeX, Latin Modern, microtype, booktabs, mathtools and TikZ installed, run pdflatex -halt-on-error Bridge.tex twice inside that folder.
- protocol.md records the starting plan. Research.md records results, boundaries and transfers. queries.tsv lists the context searches. References are linked on page 12.
- inputs.sha256 identifies the five pre-existing NIGHTFALL PDFs used for context. The originals are kept separately. The checks are self-contained. The root manifest applies to the enclosed files only.
- The reference run used Python 3.12.16 and NumPy 2.3.5. The enclosed numerical evidence is supporting material. No quantum hardware, Lean certification or independent human review is represented.

This is an AI-assisted proof note prepared for Devin J. Wright. The supplied recorded figures concern the stated mathematical model. The count of reports does not charge for the copies or laboratory shots needed to estimate a density matrix.
