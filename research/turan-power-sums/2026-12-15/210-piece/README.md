# Turán’s pure power sum constant · 210-piece certificate

Devin Wright (NIGHTFALL), 15 December 2026

For the limsup in [entry 42](https://teorth.github.io/optimizationproblems/constants/42a.html), the proposed upper bound is **68636074237/100000000000 = 0.68636074237**. This lowers [Huang’s 0.6863607438](https://doi.org/10.5281/zenodo.24502737) by 1.43 × 10⁻⁹ and our [previous submission](https://github.com/d3lefts/d3lefts/tree/85e3c23d0a33904b124229ad9d4eff250b1494c4/research/turan-power-sums/2026-12-15) by 2.3 × 10⁻¹⁰. The asterisk remains pending independent review.

## Replay

Use the [ZIP in this directory](NIGHTFALL_C42a_upper_replay_v2.zip), SHA-256 `8d497a13468821625b9e82673c60a8ac69beb44e520d897c4c4373e2a4f40891`. The earlier 106-piece bundle has the same filename. The new archive includes both profiles, both pinned Canli modules, their license and the search scripts. Only the fixed certificate and interval checks enter the numerical proof.

On 64-bit Linux with Python 3.11+, g++, unzip and 8 GiB of available memory, run from this directory

```sh
set -e
sha256sum -c SHA256SUMS
work=$(mktemp -d)
unzip -q NIGHTFALL_C42a_upper_replay_v2.zip -d "$work"
cmp nightfall210.json "$work/NIGHTFALL_C42a_upper_replay_v2/nightfall210.json"
cd "$work/NIGHTFALL_C42a_upper_replay_v2"
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
bash replay.sh nightfall
```

The [original log](nightfall210.decimal.log) and [fresh author-side replay](recheck42.log) both end in PASS for [nightfall210.json](nightfall210.json). The displayed upper endpoint of F is 0.6863607423619835, the same in both runs. The residual enclosures differ slightly. The logged margins are 8.016 × 10⁻¹² and 8.017 × 10⁻¹² respectively. The checker compares the unrounded upper endpoint with T. The older Arb experiment in the bundle concerns another profile.

## Construction and justification

Starting with [Nikolaos Vatopoulos’s 100-piece candidate](https://github.com/NikosVat/turan-c42/blob/72703467aaac1082a123966b75f654a292c1e5f7/results/A_D96_5.json), insert the knots with numerators 49, 169, 441, 841, 1369 and 2025 over 147456 and refit the phases. Keep these 107 knots, add 104 more by splitting each eligible interval near its midpoint in the square-root coordinate, then refit the phases. The exact rational phases define a piecewise linear function φ on [0,1/2]. With g = T exp(iφ), the real part of g(0) is positive. The phase excursion is less than 0.89 radians. Thus the kernel difference has modulus below T on the first half and modulus T on the second. The contraction constant is at most T < 1.

Apply [Vasileios Bakeas’s Theorem A](https://github.com/teorth/optimizationproblems/pull/302) in [Ricardo Pinho’s arbitrary-knot form](https://github.com/teorth/optimizationproblems/pull/305), building on Biró and Harcos. This gives the upper bound max(T,F). The replay bounds F at the new T on 147456 cells using a degree-16 long-double trial, exact signed GMP convolutions and directed interval arithmetic. The floating trial is checked through its residual. The comparison uses 192 individual cells followed by 1534 blocks of 96 cells. The proof of the block estimates is in the bundled README. The corrected denominator is positive and F < 0.686360742362 < T, giving the claimed bound.

The replay adapts [Arhan Canli’s MIT-licensed checker](https://github.com/arhancanli/quantavane-replays/tree/3b9fd63638ec4f90fb195811a67b86a4e1e723b2/c42). The 210-piece archive includes both original checker modules and the license. The inherited log banner says decimal Kronecker products. Here radconv.py replaces that routine with binary GMP packing. The final intervals use decimal arithmetic.

OpenAI ChatGPT assisted with the search, implementation, verification and submission. I reviewed and verified the claim, references and supporting information. This is author-side evidence. Independent replay is welcome.
