# Upstream Attribution and Licenses

This work builds on the shoulders of the following upstream researchers and repositories. Original license texts are preserved in this directory.

1. **W. Kirschenman (`[Kir2026]`)**
   - Work: Single-step untruncated mask-closed canonical-backtrack automaton `S**_{hx, hy}`, `S_4` lumping lemma, transfer-matrix bound `C_31b <= 0.678861544257 < 0.678862`.
   - Repository: `https://github.com/willk30/optimization-certificates` (commit `ab5bedb47f8814abfc041291aa6f8dc27ed3b259`, `c31b-upper/`)
   - License: MIT (`LICENSE-Kir2026-MIT.txt`)

2. **Zachary Frazier (`[Fra2026]`)**
   - Work: Balanced corner automaton and leading-1s dead-letter boundary quotient (`k4w7.kcert`, `C_31b >= 0.625620068`).
   - Repository: `https://github.com/zfrzr/chvatal-sankoff` (commit `a5133e699ba73fed76d8d934a90968df6fb67a78`, tag `corner-automata-2026`)
   - License: Apache License 2.0 (`LICENSE-Fra2026-Apache-2.0.txt`)

3. **Aditya Veer Parmar (`[Par2026c]`)**
   - Work: Balanced corner automaton certificates at larger widths (`k4w8.kcert`, `C_31b >= 0.629155079`).
   - Repository: `https://github.com/avp1598/c31-corner-gpu-certs` (commit `5e256e2f8003d156f1b6dab9bc59a27c85149d7c`)
   - License: Apache License 2.0 (`LICENSE-Par2026c-Apache-2.0.txt`, `NOTICE-Par2026c.txt`)

4. **Alex Gu (`[Gu2026]`)**
   - Work: Prefix-padded table formulation (`0^h X, 0^h Y`) and run-redistribution analysis on `C_31a`.
   - Repository: `https://github.com/FireflySentinel/optimization-constants-llm-experiment` (commit `87ea4fb29209436e83dd5d7871986fc6a3696d9f`)
   - License: MIT (`LICENSE-Gu2026-MIT.txt`)

5. **Foundational Literature**
   - V. Chvatal and D. Sankoff (`[CS1975]`), *Longest common subsequences of two random sequences*, J. Appl. Probab. 12(2), 1975.
   - V. Dancik (`[D1994]`), *Expected length of longest common subsequences*, PhD Thesis, Univ. of Warwick, 1994.
   - G. S. Lueker (`[L2009]`), *Improved bounds on the average length of longest common subsequences*, J. ACM 56(3), 2009.
   - L. Jack (`[J2026a]`), *Upper bounds on the Chvatal-Sankoff constants for alphabets of size 3 to 15*, 2026.

All code written in `src/solver_s2red.cpp`, `verify/verifier_exact.cpp`, and `verify.py` is newly written clean-room code authored by Sonny, crediting the mathematical ideas above.
