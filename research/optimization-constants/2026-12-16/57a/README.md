Download [NIGHTFALL_57a_replay.zip](NIGHTFALL_57a_replay.zip) and extract it before replay. SHA-256 `479415a157b11607a2a352f13e6acd75d622803ffd3561655f98a2a19bf83720`.

# Tao row 57a (classical Bloch constant): B < 0.4718564447

## Claim

There is a holomorphic f on the unit disk with f'(0) = 1 and

    B_f < A_AG · exp(-11039/10^9) < 0.4718564447,

where A_AG = Γ(1/3)Γ(11/12) / (√(1+√3) Γ(1/4)) = 0.471861653452682… Hence B < 0.4718564447.

Prior benchmark: Gu2026, B < A_AG · exp(-10395/10^9) < 0.47185675. Kawane's replay of Gu's certificate gives B ≤ 0.471856746242451.

Gain:
- log k improves from -10395/10^9 to -11039/10^9.
- The bound is 3.05e-7 below the listed 0.47185675.
- The bound is 3.02e-7 below Kawane's tighter replay value.

## Replay

    pip install python-flint==0.9.0
    python3 nf57a_bounds.py

This takes about 15 s on one core. The last line printed should be:

    log k < -11039/10^9, B < A exp(-11039/10^9) < 0.4718564447

The full expected output is in `expected_output.txt`. Run with assertions enabled (no `-O`).

## What changed relative to Gu (minimal patch: `patch_vs_gu.diff`)

The construction is Gu's: the same twelve strips, deformed the same way, with the same test functions. The patch only proves more about the normalisation factor k, through four changes.

1. **More vertex disks.** Gu uses 42 disks: the 8 table rows × multiplicity. We add 19 more vertex orbits along the strips, each of multiplicity 6, for 156 disks in total.
   - Each new row is obtained from Gu's E or Q rows by Gu's own propagation rule. Section 9.1 of PROOF.md: on reaching a neighbour along ray j, shift by j; an end ray maps to (-6,0) or (0,6).
   - The checker first confirms that its per-strip start lists reproduce Gu's E and Q rows, using his overlap rule.
   - The new disks are disjoint from each other and from Gu's for Gu's reason (same radius ρ = 0.56375, at distinct vertices). Their X_0 and E_0 are computed by Gu's own code.

2. **Exact operator norm.** We use ‖L‖ ≤ 1 + t/d + a_t t² (Gu's Section 7 bound before rounding), asserted below 1.00810, in place of the rounded 1.008.

3. **X outside the disks.** X = ‖P_∥∇g‖² is the integral of a nonnegative density. Gu (PROOF.md, line "the contribution outside them is nonnegative") drops everything outside the disks. We add a rigorous lower bound for X on the rest of each listed vertex's region in every strip face.
   - Each face is split into three vertex regions (kites) by the perpendicular bisectors of its edges, as in Gu's §9 disjointness argument. Kites of distinct vertices are disjoint and contain the disks.
   - In the vertex chart, the kite of the face between edges at angles a and a+2 (units π/12) is ρ ≤ r ≤ r_b(φ), where φ is the angle to the nearer edge and r_b(φ) = (cos φ − √(cos²φ − μ²))/μ, μ = 2r_m/(1+r_m²). The checker asserts r_b(0) = r_m and r_b(π/12) = σ.
   - The density is Gu's (17)/(18) with the exact G_1 = 1/(p'−ξ) − p̄'/(1−p̄'ξ) and the same table data (χ, H_0) on that angular sector: ½(|G_1|² + Re(H_0 e^{−2iθ} (Ā_0/A_0) G_1²)) dA/2π.
   - Lower bound on the density: we replace Ā_0/A_0 by S_2 = (1+B̄)/(1+B), with B = ±a_1(ξ/r_m)^12 and Gu's sign convention for rows P and Q. The difference satisfies

         |Ā_0/A_0 − S_2| ≤ η = 2δ(1+|B|)/((1−|B|−δ)(1−|B|)).

     Here δ = 0.000031 (r/r_m)^12 + 0.393·e·K·r^24 comes from Gu's own bounds |f_1 r_m^12 − a_1| < 0.000031 and |f_n| ≤ 0.393·e·(6n+3/2), with K = 13.5/(1−σ^12) + 6σ^12/(1−σ^12)² on r ≤ σ. The integrand is ½(|G_1|²(1−η) + Re(H_0 e^{−2iθ} S_2 G_1²)).
   - Integration: substitute r = ρ + s(r_b(θ) − ρ) on each half-sector and use 30×30 tensor Gauss–Legendre.
     - Nodes and weights are Arb balls (`arb.legendre_p_root`).
     - The error bound is (256/15)·M·ϱ^{−2n}/(ϱ²−1) with ϱ = 2. M bounds |F| on a complex box cover of the Bernstein ellipse, evaluated in Arb.
     - Result: kite X ≥ 0.0134899815 ± 7e-11, with worst quadrature error 3e-12.

4. **Parameter.** t = 161/20000 (Gu: 3/400), the optimum for the larger X.

Final numbers (160-bit Arb):

| Quantity | Value |
|---|---|
| X_0 (156 disks) | 0.222306907507707 |
| kite X | 0.0134899815 |
| E_0 | 0.0881597110866806 |
| coefficient | 0.1703267248 |
| log k | ≤ −1.10394735e−5 |
| B | ≤ 0.47185644437724 |

The closing chain uses decimal constants, as Gu's does.

## What is new and what is inherited

- **New:** items 1–4 above and their checks.
- **Inherited unchanged from Gu2026** (PROOF.md @ 93d0b95):
  - the construction and the log k inequality (Sections 1–6);
  - q > 0.00045706 and W < 0.500746;
  - the error budgets e_g and e_s for the disk parts;
  - the coefficient bounds on A_0;
  - the test-potential construction for E_0.
- **Inherited by Gu from Zhang2026:** Lemmas 2.5 and 3.1 and Proposition 3.2. The Ahlfors–Bers framework is also inherited.
- Kawane's independent replay covers Gu's original certificate only, not these changes.

## What checked this

- **Main certificate:** `nf57a_bounds.py`, every inequality in 160-bit Arb ball arithmetic (python-flint 0.9.0).
- **Rows:** `checks/rows_match.py` compares all 27 vertex rows (intervals, direction index, sign, multiplicity, p') with rows read off a separately written mpmath model of the triangulation (`checks/geometric`: 21,514 faces, 210 strip faces, 12 overlap faces). All 27 match.
- **Integrand:** `checks/kite_vs_disk.py` runs the kite quadrature code on the disks themselves and compares with Gu's power-series X_0 for all 27 rows. The worst relative difference is 8.3e-13.
- **Total:** `checks/geometric/kite_estimate.py` is a floating-point estimate of the same outside-disk X over every strip face of the geometric model. It gives 0.0134924 against the certified 0.0134900 for the listed vertices; the difference is the deeper vertices that are not listed.
- **Negative controls:** `checks/negative_controls.sh` runs 5 tampered copies and all 5 are refused with an AssertionError:
  - a tighter claim (−11040/10^9);
  - kite X overstated;
  - quadrature order 10;
  - kites shrunk by 0.5%;
  - t changed with the norm bound kept.
- **Not done:** no outside replay, no Lean. All checks above were written and run with AI assistance.

## Pinned inputs (SHA-256)

- teorth/optimizationproblems @ a04018c990145d84c5f951353e6948b69dbe2a76 (constants/57a.md, row Gu2026).
- FireflySentinel/optimization-constants-llm-experiment, bloch-constant @ 93d0b95156ebb653abf58e8f7fa80616efc75eb7, copied in `upstream/gu-bloch-constant-93d0b95/`:
  - PROOF.md: dfd1e81f462094a175bfc7d4f5b7d430affafb4775903ce778aea5d00f667579
  - bounds.py: 3a280479a278bb8880ada0d01de1b97184ac3f51f6f1a74f0d661e75fbc802a8
- All files in this bundle are listed in `SHA256SUMS`.

## Licence and credit

- `nf57a_bounds.py` is a modified copy of Gu's `bounds.py`, MIT licence, Copyright (c) 2026 FireflySentinel. The licence is in `upstream/gu-bloch-constant-93d0b95/LICENSE`.
- The NIGHTFALL changes and the check scripts are released under the same MIT licence.
- The construction and proof framework are due to Alex Gu (Gu2026), building on Zhang2026. The replay figure 0.471856746242451 is Kawane's (Kaw2026-57a).

## Submission

Devin Wright (NIGHTFALL), 16 December 2026. Duet (Claude, Anthropic) assisted with the refined estimates, implementation and checks. OpenAI ChatGPT assisted with replay and submission. Devin Wright personally reviewed and verified the claims, references and supporting information.
