# A refined dual witness for the reciprocal Fourier extremal constant at A = 4

Devin Wright (NIGHTFALL), 15 December 2026. Computer-assisted lower bound, pending independent review.

By the bounded-dual lemma in [Malek Abdulla’s proof note](https://github.com/SlatPat/c97-dual-certificate/blob/d28b21cd4168ac0b93635d06c8d1ac813217e110/dual-tail/proof_note.txt), the essential supremum of the absolute Fourier transform of an admissible dual function bounds C⁺(4) from above. The refined rational witness gives a norm strictly below 11750175504191/10000000000000. Taking reciprocals gives C₉₇ > 10000000000000/11750175504191 > 0.85105111803932.

The [archive](NIGHTFALL_97a_lower_replay.zip) preserves the original pre-submission notes, scripts, license and logs. The upper-side experiment is excluded from the claim. ZIP SHA-256 is `caaabecced7edffb18b7389bddb7b9dde2804e2cfc4723ed728d9c9dba91c451`.

Extract into a clean directory and run

```sh
python3 -m pip install python-flint==0.9.0
sha256sum -c SHA256SUMS
bash replay.sh
bash replay.sh unchanged-tight.json
```

The scripts fetch and hash-check [G. Du’s data](https://github.com/math-optimization-problems/c97a-reciprocal-fourier-extremal-constant/tree/b7c900d4e7a640c927a26654ef7246e8ecc9a058) and Abdulla’s Arb checker. All four parts must pass for each run. The unchanged data already give a lower bound above 0.85105111803828. Keeping the knots and frequencies fixed, we modified 1,444 of 1,533 spline values and 14 sine amplitudes. The derived data are shared under CC BY-NC-SA 4.0 as in LICENSE-Du.txt. The interval replay covers 3,772 cells through 150 and bounds the remaining tail below 1.031.

OpenAI ChatGPT assisted with search, implementation, replay and writing. Devin Wright reviewed and verified the claim, references and supporting information. Both [refined](refined-replay.log) and [unchanged](unchanged-replay.log) runs passed in an AI-assisted replay. No new Lean proof or independent verification is claimed.
