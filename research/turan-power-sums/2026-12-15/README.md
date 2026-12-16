# Turán’s pure power sum constant · 106-piece certificate

Devin Wright (NIGHTFALL), 15 December 2026

The proposed upper bound is **3431803713/5000000000 = 0.6863607426** for the limsup defining [entry 42](https://teorth.github.io/optimizationproblems/constants/42a.html). It decreases the upper bound in Jinhao Huang’s [C42rev26](https://doi.org/10.5281/zenodo.24502737) by 0.0000000012. The bound remains starred pending independent confirmation.

## Replay the submitted profile

Use 64-bit Linux with Python 3.11 or later, g++, unzip and at least 8 GiB available memory. The [v2 archive](NIGHTFALL_C42a_upper_replay_v2.zip) contains the fixed profile, checker, notes and license. The [profile](remesh6.json) and [original run receipt](refined.decimal.log) are also provided separately for inspection.

```sh
set -e
sha256sum -c SHA256SUMS
unzip -q NIGHTFALL_C42a_upper_replay_v2.zip -d replay
cmp remesh6.json replay/remesh6.json
cmp refined.decimal.log replay/refined.decimal.log
cd replay
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
bash replay.sh refined
```

Check the exit status and final PASS for remesh6.json. The archived output shows the upper enclosure for F as 0.6863607424929898 at display precision, about 1.07 × 10⁻¹⁰ below T. The comparison uses the unrounded interval endpoint. The separate Arb experiment concerns the older 99-piece profile only.

## Construction and justification

Starting with [Nikolaos Vatopoulos’s 100-piece candidate](https://github.com/NikosVat/turan-c42/blob/72703467aaac1082a123966b75f654a292c1e5f7/results/A_D96_5.json), insert the knots with numerators 49, 169, 441, 841, 1369 and 2025 over 147456 and refit the phases. The exact decimal phases define a piecewise linear function φ on [0,1/2]. With g = T exp(iφ), the real part of g(0) is positive. The phase excursion is less than 0.89 radians. Thus the kernel difference has modulus below T on the first half and modulus T on the second. The contraction constant is at most T < 1.

Apply [Vasileios Bakeas’s Theorem A](https://github.com/teorth/optimizationproblems/pull/302) in [Ricardo Pinho’s arbitrary-knot form](https://github.com/teorth/optimizationproblems/pull/305), building on Biró and Harcos. This gives the upper bound max(T,F). The replay bounds F at the new T on 147456 cells using a degree-12 trial, exact signed GMP convolutions and directed interval arithmetic. The floating trial is checked through its residual. The comparison uses 192 individual cells followed by 1534 blocks of 96 cells. The proof of the block estimates is in the bundled README. The corrected denominator is positive and F < 0.686360742493 < T, giving the claimed bound.

The replay adapts [Arhan Canli’s MIT-licensed checker](https://github.com/arhancanli/quantavane-replays/tree/3b9fd63638ec4f90fb195811a67b86a4e1e723b2/c42). V2 includes both original checker modules and the license. The inherited log banner says decimal Kronecker products. Here radconv.py replaces that routine with binary GMP packing. The final intervals use decimal arithmetic.

OpenAI ChatGPT assisted with the search, implementation, verification and submission. I reviewed and verified the claim, references and supporting information. This is author-side evidence. Independent replay is welcome.
