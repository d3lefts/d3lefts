# C_68a lower bound: c_2 >= 5275503/10000000 = 0.5275503 (benchmark-size gain)

## Claim
Korenblum's constant for the Bergman space (table row 68a, normalisation of the page) satisfies

    c_2 >= 5275503/10000000 = 0.5275503

inside the method of [Wik2026b] (Theorems 1.2, 4.6, 5.1 and Lemma 6.1 of arXiv:2611.39110v1, cited, not re-proved).

Gain: +2.95e-7 over the current table entry 0.527550005* [Tir2026-68a]; +3.0e-7 over [Wik2026b] 0.52755.
This is a **benchmark-size** gain: same method, same atom positions, re-optimized weights. An LP over these
atoms puts the method's ceiling near c = 0.5275503-0.5275504, and adding 150 radial and 400 kernel atoms
moved it by under 1e-8, so a larger gain needs a new idea, not more polish.

## What is new and what is inherited
Inherited (unchanged):
- The method and all theorems: Wikstrom [Wik2026b].
- Atom positions: 26 of the 27 radial points t_i and 720 of the 749 kernel points s_j of the [Wik2026b] /
  [Tir2026-68a] certificate; R = 0.99999.
- The primary verifier `verify_c68a.py` + `c68a_sweep_u128.c` of [Tir2026-68a] (Nakul Tiruviluamala,
  theslyprofessor/korenblum-c68a @ 841d6aa), which follows Kawane's clean-room replay [Kaw2026-68a].

New:
- c = 0.5275503 and first radial atom t_0 = q = c^2 = 0.27830931903009 (exact).
- All 27 radial and 720 kernel weights, re-optimized by a linear program at the larger c
  (cutting planes over every degree k; `tools/`). 29 kernel atoms got weight zero and were dropped.
- Tail B start moved from k_B = 2,230,322 to k_B = 2,240,000 (the old start no longer closes with the new
  weights). This is valid for any k_B >= the sweep range because J_k = gamma_R * int_R^1 (1-r) r^k dr
  >= gamma_R (1-r2)(r2-r1) r1^k for R <= r1 < r2 <= 1, and each t_i^k / r1^k decreases in k.
- Negative control 5 (gamma_R degraded) now uses -10% instead of -1%, because the Tail B comparison has
  about 8% room at the new k_B. Negative control 6 now tests c = 0.52755031 (+1e-8 above the claim).
- An independent second checker `check68a_arb.py` (ball arithmetic via FLINT/Arb, 320 bits), written
  without the primary verifier's code: its own enclosure of Phi with an explicit tail bound, its own
  Tail B argument (no r1/r2 window; uses that (k+1)(k+2) t^k decreases for k >= k_B = 2,000,000 and that
  1 - R^{k+1}(1+(k+1)(1-R)) increases), and a point-by-point check of every degree 0 <= k <= k_A - 1.

## Checks and results
1. Primary (adapted [Tir2026-68a] verifier, 260-bit rationals + zero-float C99 u128 sweep): PASS.
   gamma_R = 8.7522188654e-3; Tail A k_A = 2,495,765; Tail B k_B = 2,240,000
   (LHS >= 9.9192068e-17 > RHS <= 9.1558158e-17); exact degrees 0..1461 with all 720 kernel atoms:
   min A_k/tau_k = 3.247e-9 at k = 407, min B_k/tau_k = 3.998e-9 at k = 726; u128 sweep of
   2,494,303 A-degrees and 2,238,539 B-degrees: min 3.739e-9 (A, k = 898,907), 4.129e-9 (B, k = 38,365).
   6/6 red controls rejected (c = 0.52756; radial weights x(1-1e-7) and x(1+1e-7); a dropped kernel atom;
   gamma_R -10% at Tail B; c = 0.52755031).
2. Independent Arb checker: CERTIFIED, every degree k < k_A for A and k <= 2,000,000 for B plus its own tail;
   min A/tau = 3.2475e-9 at k = 407, min B/tau = 3.9987e-9 at k = 726 (agrees with check 1).
   4/4 controls rejected (c = 0.52755031; radial weights x(1-1e-7), x(1+1e-7); a dropped kernel atom).
   Cross-check: the same Arb checker also certifies the [Tir2026-68a] certificate and reproduces its
   published minimum 2.84806e-8 (k ~ 187,022).
Both checks were run by Claude in a Linux x86_64 cloud workspace; logs are in `receipts/`. Neither is
outside review, and the method's theorems are cited from [Wik2026b], not formalized.

## Replay (one command)
    sh replay.sh
Needs python3 3.10+, cc, curl, patch, and `pip install python-flint` (check 2). It downloads the two pinned
[Tir2026-68a] files (commit 841d6aa, SHA-256 checked), applies `verify_c68a.patch`, runs check 1, then
check 2 and its four negative controls. About 1.5 minutes.

## Files
- `c68a_cert_0.5275503.json`: the witness (c, R, 27 radial atoms, 720 kernel atoms; exact decimals).
- `verify_c68a.patch`: diff from the pinned `verify_c68a.py` to the adapted primary verifier.
- `check68a_arb.py`: the independent checker.
- `replay.sh`: the one replay command.
- `tools/`: float model, LP and cert writer used to find the weights
  (`python3 tools/opt.py <Tir2026-68a c68a_cert.json> 0.5275503 sol.json 1e-3`, then
  `python3 tools/mkcert.py sol.json out.json <Tir2026-68a c68a_cert.json>`); not needed to verify.
- `receipts/`: logs of both checks, the controls and the cross-check.
- `SHA256SUMS`.

Pinned inputs (downloaded by replay.sh, not redistributed here):
- theslyprofessor/korenblum-c68a @ 841d6aa44344bee923a85f5813e4d4988ef68dd0
  - verify_c68a.py  80ae3cf2713167b5616191b821893ecd934c97f486434cee4e83b0596ceaf520
  - c68a_sweep_u128.c  2dc02b2c4085fa8bf94be9c019d337b994882603dd863ad4a4008545b909ec69
  - c68a_cert.json (source of atom positions)  f7e329f68ad9bb0e497f44229a7a72f8835a40ac54663cc2e62126e9871e32a1

## Licences and credit
- Method and original certificate: Wikstrom [Wik2026b], arXiv:2611.39110v1; certificate and programs at
  doi:10.5281/zenodo.24636468 (licence not checked here; that page was not reachable from this workspace).
- Primary verifier and c-push: Nakul Tiruviluamala [Tir2026-68a]. That repository has no licence file, so this
  bundle ships only a patch and downloads the original. The verifier closely follows Reid Ryo Kawane's
  Apache-2.0 replay [Kaw2026-68a] (mrsoarer-rgb/optimization-constants-replays @ da9c865).
- New in this bundle (weights, patch, `check68a_arb.py`, `tools/`): found and certified by Claude
  (Anthropic AI model) working in dev's workspace; offered under Apache-2.0 to match [Kaw2026-68a].
- Check 2 uses python-flint / FLINT (LGPL-3.0+), installed separately.

Devin Wright (NIGHTFALL) personally reviewed the result, references and supporting material. AI assisted with the work. Independent third-party replay is welcome.
