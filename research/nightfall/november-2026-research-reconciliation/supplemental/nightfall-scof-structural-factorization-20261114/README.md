# SCOF v1.0 — reproducibility

Run from this directory:

```bash
python3 verify_scof.py > check_results.json
python3 - <<'PY'
import json
x=json.load(open('check_results.json'))
assert x['cases_passed']==30
print('PASSED:',x['cases_passed'])
PY
sha256sum SCOF_THEOREM_AND_PROOF_20261114.md verify_scof.py check_results.json
```

The proof is in `SCOF_THEOREM_AND_PROOF_20261114.md`. The checker is **not** a proof by exhaustion: it is a separate source-reconstruction check against finite adversarial cases. Rational arithmetic is exact; square roots use 60-digit `Decimal` with a `1e-45` numerical tolerance. No GitHub or Lean compilation occurred for the new abstract theorem in this package.
