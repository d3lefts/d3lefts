# 81a (Brun's constant) upper bound: C_81a < 2.076091* (certified 2.0760905432)

**Claim.** On the same basis as [Gu2026] and [Tir2026-81a] (the zero theorem of [OAI26e], Platt–Trudgian's
C < 1.320324, Chaffin's block counts to 10^19 through B_rem), Brun's constant satisfies

    B < B_rem + P_0 + zeros = 1.8415888497 + 0.2294471949 + 0.0050544986 = 2.0760905432 < 2.076091.

**Gain.** Against teorth/optimizationproblems main @ `94959b2` (16 Dec 2026):
- vs the live best [Tir2026-81a] (printed 2.076299, certified 2.0762963712): **2.08·10⁻⁴ below** the printed value
  (2.058·10⁻⁴ below its certified value).
- vs [Gu2026] (printed 2.076423): 3.32·10⁻⁴ below.

This is a sharper lemma, not parameter polish. Re-tuning (t, a, B_0) inside [Tir2026-81a] with Gu's lemma gains
only about 5·10⁻⁶; replacing the lemma constant gives the rest.

## What is new and what is inherited

New (NIGHTFALL, with AI assistance):
- **Lemma (1′).** Gu's weight-sum estimate (1), |G(z)/b − log z − A| ≤ 0.91 z^(−2/5) for z ≥ 6440, becomes
  ≤ 0.19 z^(−2/5) for z ≥ 6000 and ≤ 0.179 z^(−2/5) for z ≥ 12000. Proof below; machine-checked by
  `lemma/lemma81.py` and, independently, `lemma/lemma81_check.py`.
- Parameters (t, a, B_0) = (479/2000, 567/1000, 9/40), re-optimised for the new constants.
- Range check for both uses of the lemma. Gu's (3) applies (1) at z ≥ z_0 and at z/2 ≥ z_0/2, and Gu's text
  requires z_0 > 12880. [Tir2026-81a]'s verifier checks only z_0 ≥ 6440 while using z_0 = 12365.1, so (1) was
  applied at z/2 ≈ 6182.6 < 6440. That is harmless (Gu's constant still holds there: [8/6182^(8/5) +
  .15(e^.876 − 1)]/b < 0.888), but the patched verifier now checks z_0 ≥ 12000 and z_0/2 ≥ 6000
  (here z_0 = 12339.34, z_0/2 = 6169.67).

Inherited unchanged: everything else in Gu's proof (`brun-constant/PROOF_upper.md` @ `e0d28fe`, sha256
`bd7aad86…3746483`), including the identity G(z) − b(log z + A) = Σ c(k)E(k/z), the bound (2) on E and the
inclusion–exclusion identity for E; V = 43.399, h = 0.35, B_rem ≤ 184158884967281558953693/10²³, C < 1.320324;
and Nakul Tiruviluamala's exact verifier (`verify_c81a.py` @ `1b6f0f0`), of which only the lemma constants, the
range check, the default parameters, the docstring and the negative controls are changed
(`verifier/c81a-lemma1prime.patch`, 170 lines).

## Checks run

1. Inherited replay: [Tir2026-81a]'s verifier as published gives CERTIFIED_PASS, 2.0762963712.
2. Patched verifier (exact `fractions.Fraction`, stdlib only): CERTIFIED_PASS, 2.0760905432 < 2.076091;
   7/7 negative controls refused (`receipts/verify_c81a_patched.json`).
3. Lemma (1′) checker 1, `lemma81.py` (Arb via python-flint at 160 bits, 256 cells per octave, j, q ≤ 10⁶,
   Euler products to 10⁷): max over z ≥ 6000 is 0.18969 ≤ 0.19; over z ≥ 12000 it is 0.17886 ≤ 0.179.
4. Lemma (1′) checker 2, `lemma81_check.py`, written separately (mpmath intervals at 192 bits, 240 cells per
   octave, c1 and c2 built by prime-tree search in exact fractions, upward-rounded floats summed with `math.fsum`,
   Euler products to 3·10⁶): 0.18982 ≤ 0.19 and 0.17899 ≤ 0.179. It also checks the identity c = c1 * c2
   exactly for k ≤ 20000 and Gu's identity for E at sample points.
5. Second evaluation of the bound, `check/upper_iv.py` (mpmath intervals, written from the structure of Gu's
   `upper_bounds.py`, sharing no code with the verifier): upper ∈ [2.07609012824835, …] < 2.076091.
6. Negative controls (`receipts/negative_controls.txt`), each refused: lemma claims 0.185/0.175 (checker 1);
   a planted wrong c1(11) (checker 2, caught by the c = c1 * c2 identity); target 2.076090, Gu's constant 0.91 at
   [Tir2026-81a]'s parameters, and t = 0.23 (z_0 below the lemma's range) in `upper_iv.py`; plus the 7 in step 2.

All checkers were written by an AI assistant (Claude) for NIGHTFALL; steps 1–2 run Nakul Tiruviluamala's code.
Independent replay is welcome.

## Replay

    bash replay.sh      # about 3 minutes; needs git, patch, python3 with numpy, python-flint, mpmath

It checks `SHA256SUMS`, clones theslyprofessor/brun-constant-c81a at `1b6f0f07abbb79be06efccc7b9998ebf692cf0e9`,
checks `verify_c81a.py` against sha256 `ac8967ad…5686ea8`, runs it, applies the patch (result sha256
`c272e25d…9f67873`), runs it, runs both lemma checkers and `upper_iv.py`, then the negative controls, and stops
on the first disagreement. Receipts from our run are in `receipts/`.

## Argument (enough to verify)

Notation as in Gu §1: δ = 5/16, D = 8/35, b = δ/C, A = Σ_{p|210} log p/(p−1),
G(z) = Σ_{d∈𝒟} e^(−d/z)/κ(d), E(x) = Σ_{(n,210)=1} e^(−nx)/n − D(A − log x), and Σ_k c(k)k^(−s) =
∏_{p>7}(1 + (2p^(−s) − p^(−2s))/m_p) with m_p = p(p−2). Gu shows err(z) := G(z) − b(log z + A) = Σ_k c(k)E(k/z).

**Lemma (1′).** |err(z)|/b ≤ 0.19 z^(−2/5) for z ≥ 6000, and ≤ 0.179 z^(−2/5) for z ≥ 12000.

1. *Factorisation.* With X = p^(−s), 1 + (2X − X²)/m = (1 + 2X/(m − X²))(1 − X²/m). So c = c1 * c2, where c1 is
   multiplicative, supported on n coprime to 210 with every exponent odd, c1(p^(2j+1)) = 2/m_p^(j+1) ≥ 0, and
   c2(q²) = μ(q)/∏_{p|q} m_p for squarefree q coprime to 210 (c2 = 0 elsewhere).
2. *Rearrangement.* Σ c1(j)j^σ = ∏(1 + 2p^σ/(m_p − p^(2σ))) =: M1(σ) < ∞ for σ < 1, Σ|c2(q²)|q^(2σ) < ∞ for
   σ < 1/2, and |E(x)| ≤ α(σ)x^σ for 0 < σ ≤ 2. So the double series converges absolutely and
   err(z) = Σ_q c2(q²)e1(z/q²) with e1(y) = Σ_j c1(j)E(j/y); hence
   |err(z)| ≤ Σ_q |c2(q²)| Σ_j c1(j)|E(jq²/z)|.
3. *Cells for E.* Cut x > 0 into cells [2^(g/M), 2^((g+1)/M)]. For 2^(−12) ≤ x ≤ 2^12 use Gu's identity
   E(x) = Σ_{j|105} μ(j)E2(jx)/j with E2(y) = ½ log((y/2)coth(y/2)) ≥ 0 increasing: on a cell, E lies between
   P(x0) − N(x1) and P(x1) − N(x0), where P and N collect the terms with μ = +1 and −1. Below 2^(−12) use
   |E| ≤ 8x² (Gu's (2)); above 2^12, 0 < E(x) − D(log x − A) ≤ 2e^(−x). α(σ) is the largest cell value over x^σ
   (for x ≥ 2^12, (log x − A)x^(−σ) is decreasing once log x − A > 1/σ, which holds for σ ≥ 3/10).
4. *Inner sum.* If j is in cell f and y in cell k, then j/y lies in cells f−k−1 or f−k. So for y in cell k,
   Σ_{j≤J} c1(j)|E(j/y)| ≤ Σ_f W_f max(E*_{f−k−1}, E*_{f−k}), with W_f = Σ_{j≤J, j in cell f} c1(j). The tail
   j > J is at most α(1/2)y^(−1/2)(M1(1/2) − Σ_{j≤J} c1(j)√j).
5. *Outer sum.* q ≤ Q is summed the same way over cells of q². For q > Q, |e1(y)| ≤ min(β_a y^(−4/5),
   β_b y^(−3/10)) with β = α(σ)M1(σ), and the weights w(q) = |c2(q²)|q² = ∏_{p|q} p/(p−2) satisfy
   Σ_{q≤t} w(q) ≤ λt for t ≥ Q, with λ = D∏(1 + 2/(p(p−2))) + c0∏(1 + 2/((p−2)√p))/√Q and
   c0 = max_{0≤n<210}(#{k ≤ n : (k,210) = 1} − 8n/35) (write w = 1 * g, g(p) = 2/(p−2), and count n ≤ t/d
   coprime to 210). Partial summation with the decreasing φ(t) = min(β_a z^(−4/5)t^(−2/5), β_b z^(−3/10)t^(−7/5))
   gives Σ_{q>Q} ≤ λ(Qφ(Q) + ∫_Q^∞ φ).
6. *Euler products* are taken exactly up to P (10⁷, resp. 3·10⁶) with the tail bounded through
   π(x) < 1.25506x/log x: Σ_{p>P} p^(−s) ≤ 1.25506 s P^(1−s)/((s−1)log P).
7. *z-cells* run from the cell containing 6000 up to 2^40, each bounded by z_hi^(2/5)(head + q-tail at z_lo)/b with
   b ≥ (5/16)/1.320324. For z ≥ 2^40 every term times z^(2/5) decreases in z, so one closed form covers it
   (about 0.155). The maxima are in step 3 and 4 of "Checks run".

Numerically the true value of z^(2/5)|err(z)|/b near z = 6000–12000 is about 0.005, so the lemma still loses a
factor of about 35; with constant 0 the same proof would give about 2.07605, so roughly 4·10⁻⁵ is left in this step.

**Where it enters.** In Gu's (3), for v ≥ V the error terms become err_G = 0.179 z_0^(−2/5) (was 0.0207) and
4 · 0.19 (z_0/2)^(−2/5) (was 0.11). This lowers ε in (4) from 0.00371427 to 0.00074384, which lowers the main term
P_0 and the zero sum; nothing else in the proof changes.

## Licences and credit

- `verify_c81a.py` is Nakul Tiruviluamala's ([Tir2026-81a], theslyprofessor/brun-constant-c81a @ `1b6f0f0`). That
  repository has no licence file, so it is not included; `replay.sh` fetches it at the pinned commit and checks its
  hash, and we ship only our patch.
- The proof being modified and the structure of `check/upper_iv.py` are Alex Gu's ([Gu2026],
  FireflySentinel/optimization-constants-llm-experiment @ `e0d28fe`, MIT, `LICENSES/LICENSE-Gu-FireflySentinel-MIT.txt`).
- [OAI26e] zero theorem; Platt and Trudgian [PT2018] constants; Chaffin's twin-prime block counts (via [Gu2026]);
  Rosser and Schoenfeld for π(x) < 1.25506 x/log x.
- `lemma/*`, `check/upper_iv.py` (other than Gu's structure), `verifier/c81a-lemma1prime.patch`, `replay.sh`:
  NIGHTFALL, MIT.
- Table: teorth/optimizationproblems (Apache-2.0); no files from it are included.

## AI assistance

The lemma, its proof, both lemma checkers, the patch, the interval re-evaluation and this bundle were produced by
an AI assistant (Claude) working for NIGHTFALL.

Devin Wright (NIGHTFALL) personally reviewed the result, references and supporting material. AI assisted with the work. Independent third-party replay is welcome.
