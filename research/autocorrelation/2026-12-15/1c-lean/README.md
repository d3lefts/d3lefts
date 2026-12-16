# Barnard–Steinerberger autocorrelation upper bound

Devin Wright (NIGHTFALL), 15 December 2026

The revised bound is **2053835721/5000000000 = 0.4107671442**. It improves the earlier 0.4107671455 submission by 0.0000000013. The revision changes the second concentration pass and reoptimizes the first two dual regions. The second pass ends at 0.40357 and the two regions meet at 0.40363.

[Download the Lean project and replay scripts](NIGHTFALL_1c_lean_0_4107671442.zip). This adapts [G. Du’s Lean development](https://github.com/math-optimization-problems/c1c-barnard-steinerberger-constant/tree/c0cc0c905a12749529ed35e0da5dc05f280e0a2d) under CC BY-NC-SA 4.0, following Sonny’s spike–background method. See NIGHTFALL_RETARGET.md inside the ZIP for the parameter changes. The exploratory remarks on smaller targets describe trials with particular certificates and do not establish an optimality barrier.

## Reproduction

With Lean 4.36.0 through elan, Git and Python 3, run the following from the directory containing the ZIP and SHA256SUMS.

```sh
sha256sum -c SHA256SUMS
unzip NIGHTFALL_1c_lean_0_4107671442.zip
cd lean_0.4107671442
sha256sum -c SHA256SUMS.txt
python3 scripts/check_tree.py .
python3 scripts/lean_scalar_check.py .4107671442 .1761513754651 .0206257009688 .0000001396029 .000005414 .0076197874994 .000915114
lake exe cache get
lake build Solution AxiomAudit
lake env lean AxiomAudit.lean
```

The theorem in Solution.lean gives an integrable product at a shift in [0,1] for every nonnegative integrable real function. The separate Challenge.lean statement template has a placeholder and is outside the solution’s import chain. BUILD_RECEIPT.txt records a successful author-side build and the axiom audit for AutocorrelationC1c.autocorrelation_upper_bound reports only propext, Classical.choice and Quot.sound. No independent verification or registry entry is claimed.

OpenAI ChatGPT assisted with the search, code, Lean adaptation, verification and submission.
