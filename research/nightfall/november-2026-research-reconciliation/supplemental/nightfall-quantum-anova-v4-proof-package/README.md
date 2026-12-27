# NIGHTFALL Quantum ANOVA v4 — Readout Separation

## Main deliverables

- `MAIN_MANUSCRIPT.md`: exact theorems, complete mathematical proofs, quantitative two-qubit witness, asymptotics, limitations, and dated literature comparison.
- `MAIN_MANUSCRIPT.pdf`: typeset reading copy.
- `checker_exact.py`: independent exact rational checker with an independent physical GHZ Born-rule computation.
- `checker_adversarial.py`: independent density-matrix numerical replay and adversarial randomized separable POVMs.
- `run_audits.sh`, `*_output.txt`: reproducibility commands and saved receipt outputs.
- `SHA256SUMS`: source/artifact provenance.

## Run

```bash
bash run_audits.sh
sha256sum -c SHA256SUMS
```

Requirements: Python 3 with NumPy (and no unusual quantum packages). `checker_exact.py` uses only Python standard library. `checker_adversarial.py` uses NumPy. To re-typeset manuscript, use `pandoc MAIN_MANUSCRIPT.md --pdf-engine=xelatex -o MAIN_MANUSCRIPT.pdf`.

## Claim-control gate

Proofs are manuscript-level and audited numerically/exactly in the cases stated. No independent human review, Lean kernel certificate, global priority certification, or authorization for publication is asserted. This package is an independent new result building on the preserved v3.1 archive, not a silent replacement for it.
