# Exact forcing thresholds — v2.4 reproducibility packet

Companion to Devin J. Wright, *Exact forcing thresholds for consecutive four- and five-shuffles in permutations: Multiscale certificates via comparison posets*, v2.4 (30 November 2026). The publication PDF is provided separately. The mathematical content and exact computational data are unchanged from certified v2.1.

## Replay
Requires g++ (C++17), Python 3.10+, bash. Run `sha256sum -c SHA256SUMS` to verify the packet and `bash run_all.sh` to rebuild, replay both main cases, compare the frozen outputs and run the two Python checkers. Do not compile with `-DNDEBUG`; assertions are verification checks.

- `replay.cpp`: exhaustive labelled graph, exact matching, acyclicity, dynamic walk counts, traversal, exact cover and lower witnesses (k=4,5; 32-bit masks).
- `check_exceptions.py`: independent exceptional-label decoding, pair avoidance, overlap, closure, triple exclusion, quadruple partitions and symmetry; not an independent full graph reconstruction.
- `check_small_k.py`: exact separate Python implementation for k=2,3 and lower witnesses.
- `.log` and `.txt`: frozen outputs; `four_exceptions.txt` is intentionally empty. Pattern ranks are zero-based; printed positions and starts are one-based.
- The final publication PDF and LaTeX source are distributed separately.
- `VERSION_CORRESPONDENCE.md`: immutable certification links and PDF/source hashes. `provenance/` preserves the original certified v2.1 PDF and TeX.

## Verification status
The original complete v2.1 Lean certification was reconciled on 30 November 2026. The v2.4 editorial revision retains the original mathematical content and receipts; it does not claim a new certification run. The original full C++ replay occurred on 29 November. AI reviews by Claude and Gemini were reported by the author; no human refereeing or exhaustive global priority clearance is claimed.
