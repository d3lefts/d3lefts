# Wright Certificate Engine v3.0 — NIGHTFALL referee package

**Date:** November 10, 2026. **Status:** Research manuscript for independent/adversarial refereeing, not publication-cleared.

Principal files:
- `Wright_Certificate_Engine_v3.pdf`: compiled 22-page manuscript
- `Wright_Certificate_Engine_v3.tex`: authoritative, editable LaTeX source
- `CLAUDE_REFEREE_REQUEST.md`: adversarial review instructions
- `CHANGELOG_v2_to_v3.md`: exact repairs, mathematical additions, exclusions and status
- `checks/v3_extensions_exact.py`: new finite exact arithmetic checks; no third-party Python packages
- `independent_audit/independent_checker.py`: separate two-bit rational all-pairs and float-root localization test
- `v3_extensions_output.json` and `independent_audit_output.txt`: actual run outputs
- `provenance/Wright_Certificate_Engine_v2_original.tex`: unchanged v2 source
- `checks/audit2.py`, `checks/localized_test.py`, `checks/antipodal_stress.py`, `checks/pointwise_lp.py`: original v2 scripts preserved (some not rerun)
- `SHA256SUMS.txt`: hashes for auditable bytes

Replay:

```bash
python checks/v3_extensions_exact.py
python independent_audit/independent_checker.py
pdflatex -interaction=nonstopmode -halt-on-error Wright_Certificate_Engine_v3.tex
pdflatex -interaction=nonstopmode -halt-on-error Wright_Certificate_Engine_v3.tex
sha256sum -c SHA256SUMS.txt
```

Actual authoring environment: Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0, pdflatex. The new v3 extension checker uses Python standard library only.

**Research provenance:** Work directed by Devin J. Wright under NIGHTFALL Constellation. The source v2 was prepared with Claude assistance, the related adaptive and certificate-sampling notes with ChatGPT, and the v3 integrated revision and added proof/checker work with GPT-6. These are research contributions and checks, not human peer review. The weighted antipodal theorem is imported from Turturean (arXiv:2611.09773); see bibliography. No external submission was made in this session.

**Open decisive gap:** The source-to-source priority of localized weight removal and the comprehensive nonauthor review of the proof chain remain incomplete. The improved squared-influence exponent `(2,4)` is NOT proved; only a crossing-probability result has that scaling.
