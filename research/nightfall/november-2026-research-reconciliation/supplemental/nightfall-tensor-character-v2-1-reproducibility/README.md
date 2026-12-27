# NIGHTFALL Tensor Character v2.1

30 November 2026. Editorial revision following the author-supplied Gemini and Claude reviews of v2.0. Gemini recommended acceptance; Claude reported no mathematical errors after independently re-deriving the theorem chain. These are AI reviews, not human refereeing or Lean certification.

Changes: define real-valued sign functions, clarify Theorem 1 domain and image, rename the multiplier to Phi, the log norm constant to C_h and the root-influence budget to Gamma, sharpen the crude log constant to 2^h h^h as suggested, correct the first-gain wording, move the named checker hash before its results table, add repository URL and verified arXiv:2611.11626 exposition citation. No change to the asymptotic theorem statements or low-degree refinements.

Build: `latexmk -pdf -interaction=nonstopmode -halt-on-error NIGHTFALL_Tensor_Character_v2.1.tex`.
Replay: `python3 check_direct.py`; compare with `check_direct.out`. Exact finite replay passed and the checker bytes match v2.0. The accompanying historical checkpoint is unchanged. All 12 PDF pages rendered successfully; LaTeX reported no warnings. No new Lean runs, repository changes or publication.
