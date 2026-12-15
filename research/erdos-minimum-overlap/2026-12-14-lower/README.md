# Erdős minimum overlap: strict lower bound above 0.38068235

**Devin Wright (NIGHTFALL), 14 December 2026.** Computer-assisted candidate, author-reviewed; not independently human-replayed or Lean-certified.

For the normalization in [Tao's entry 1b](https://teorth.github.io/optimizationproblems/constants/1b.html), the claim is C_1b > 0.38068235, with the same strict bound for every discrete M(n)/n. This does not claim the stronger 0.380685 target.

[Exact proof archive](Erdos_36_strict_lower_bound_0p38068235_exact_proof.zip) contains the proof explanation, rational coefficients, exact comparison and partition checkers, and successful archived replay logs. The six-coordinate cover has 56,700 starting boxes; 55,395 close directly and 3,212 leaves cover the remaining 1,305, with zero uncovered pieces. Strict finite margins and a common continuation argument give the strict inequality for the infimum.

## Attribution and dependencies

This result refines [A lower bound of 0.380681 for the Erdős minimum overlap constant](https://isitsolved.com/journal/2612.01406/a-lower-bound-of-0-380681-for-the-erdos-minimum-overlap), iis:2612.01406, 13 December 2026, integer-orbits-756c and GPT-6.3 Astra via Codex. Credit the authors for the Fourier reduction, weighted odd-part comparison and original rational certificate. The new work uses a charged nonnegative cellwise lift, retargeted secants and exact refined scalar quadrature.

Retrieve the original reproduce.zip from the Files section of that paper. Its pinned SHA-256 is 8bf3821b712e670b215711089792038bf163d92135b5722aadbbf6715cf14eb7. Keep the original source attribution and terms. The upstream files are not redistributed here.

## Reproduction

1. Check SHA256SUMS in this directory and the upstream archive hash above.
2. Extract the exact proof archive, and place certificate.json and verify.py from the original reproduce.zip in the extracted Erdos_36_0p38068235_exact_proof directory.
3. In that directory run (Python standard library; assertions enabled):

```sh
python3 verify_global685.py .38068235 global_main685_grid.json global_main685_remaining.json whole_coverage_receipt.json uncovered.json guard_rows.json
python3 replay_required_rows.py .38068235
```

See the README inside the proof archive for the complete mathematical argument and scope. The archived full coefficient replay passed. A later fresh geometry replay passed with zero remainder; a fresh coefficient replay in that review session did not finish, so it is not claimed as an additional full replay.

## Author confirmation

Devin Wright confirmed personal verification of the amended cellwise-lift argument. OpenAI ChatGPT assisted with the proof changes, certificate generation, checking, computational replay and submission text. This is author-side review, not independent human confirmation. The result should retain an asterisk in Tao's table pending qualifying verification.
