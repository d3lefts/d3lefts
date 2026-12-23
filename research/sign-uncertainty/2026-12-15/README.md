# A Gaussian–Fejér correction for positive sign uncertainty in dimension one

Devin Wright (NIGHTFALL), 15 December 2026

The proposed starred upper bound for [Tao’s 93a](https://teorth.github.io/optimizationproblems/constants/93a.html) is **0.30330496479969**. The exact squared radius is 30330496479969/100000000000000. This reduces Sonny’s 0.3033145476 by 0.00000958280031.

[Download the certificate and checkers](NIGHTFALL_93a_upper_replay.zip). The [mathematical argument](PROOF.md) is the README inside the ZIP. The base calculation only proves the intermediate upper bound 0.30331366641664. The Gaussian–Fejér term then certifies the remaining interval down to radius 0.5507313. Both steps are needed for the stated bound.

## Reproduction

Use Python 3, python-flint, mpmath, GCC and the GMP and MPFR development packages on Linux. In this directory run

```sh
set -e
sha256sum -c SHA256SUMS
work=$(mktemp -d)
unzip -q NIGHTFALL_93a_upper_replay.zip -d "$work"
cd "$work"
bash replay.sh
```

The [Arb replay](arb.log) includes negative controls. The [MPFR replay](mpfr.log) uses a separate mpmath interval calculation for the short interval. Both are author-side checks. No Lean proof or outside verification is claimed.

Sonny supplied the [3,267-pair witness and baseline verifiers](https://github.com/SonnyChecksIn/sign-uncertainty-upper-bound-93a/tree/1b84cb3b7dacdd248717bb290ca3efce13571b41), building on Tejasvi Singh Tomar’s Gaussian-pair method. The original coefficients and tail data are unchanged. The archive retains the upstream credits and licenses.

OpenAI ChatGPT assisted with search, implementation, proof drafting, verification and submission. Devin Wright reviewed and verified the claim, references and supporting information. Independent replay is welcome.
