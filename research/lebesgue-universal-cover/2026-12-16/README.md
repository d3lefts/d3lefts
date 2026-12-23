# Lebesgue's convex universal cover (Tao 13b)

**Proposed upper bound: C₁₃ᵦ < 0.844085539018.** The cover area is
enclosed in [0.84408553901788412434, 0.84408553901788412708],
about 6.48669e-7 below the upper bound in Alex Gu's table entry
(0.84408618768656634*). This is a different convex cover, not just
tighter rounding of the same area.

## Replay

    python3 replay.py

Python's standard library suffices, with no downloads. Do not use -O.
The replay pins and checks the unmodified upstream sources before
applying the documented retargeting in memory. Exact interval engines
are Gu's decimal 10^55, and Kawane's independently written decimal
10^60 and binary 2^200. The checkers reject an area target below the
computed area and a chord perturbation that violates the proof.
See receipt.txt. There is no new Lean proof or external replay.
Devin Wright (NIGHTFALL), 16 December 2026 UTC. Dot (OpenAI) assisted with the refinement and replay package. ChatGPT assisted with replay and submission. The author personally reviewed and verified the claims, references and supporting information.

The bundled ZIP preserves the original pre-submission package. Running python3 replay.py reproduced receipt.txt byte for byte. The inherited area_17d_enclosure_match flag is hard-coded in the upstream checker. Use the reported 20-place endpoints and the explicit strict area test for this cover.

## Geometry and proof changes

Use the boundary and placement argument in Gu's included PROOF.md
with these exact parameters in Sections 1 and 2:

| Parameter | Gu | Retargeted |
|---|---:|---:|
| a | 19/150 | 190339/1500000 |
| b₀ | 13/400 | 516/15625 |
| c₀ | 1287/10000 | 16053/125000 |
| tan(δ/2) | 27/500 | 27113/500000 |

As before σ = π/6 − 2 arctan(2a) and d₀ = D(c₀).
This retains six unit-circle arcs and the algebraic arc Γ. No vertex
incidence, sign convention, symmetry, tangent definition, or point
ordering in the construction is replaced. The top chord and side
cuts move; δ is a parameter of the coverage proof, not a cut itself.

The old proof's narrow decimal intervals describe the old values.
For the new values, replace those display ranges by the actual
qualitative hypotheses used in the argument:

- Section 2: 0 < δ < π/6, a < c₀ < d₀ < D(a) < √3/6,
  λ>0, μ>0, and the same projection and monotonicity signs. In (4)
  it is enough that m₀, m₁, m₂ and the two ray coefficients are
  positive. The new lower enclosures for m₀, m₁, m₂ are
  0.000000203210, 0.000146093860, and 0.000001063835.
- Section 3: check b₀ < β(T) < a, negative coordinate derivatives,
  positive curvature and positive branch projections on the whole
  curve. The enclosure for det(Γ′,Γ″) is strictly above 0.000001857751.
  Recheck the normal-sector ordering and the straight-piece signs.
- Sections 4–5: keep all reflection identities and support tests.
  Strict bounds such as 0.515 in a top-exit test can be replaced by
  the threshold 1/2 which is the support-line level. Where the
  source uses a numerical margin to establish a sign, recheck the
  sign itself. No acceptance test is removed from the coverage or
  convexity argument.
- Section 6: use the same area calculation with the new points:
  the shoelace sum, six circular-segment excesses, and the
  algebraic-arc Green integral with Taylor remainder.

The inherited proof uses constant-width completion and the
sign-changing zero of the support deviation. The computation
revalidates the hypotheses of that proof, not those analytic
theorems themselves.

## Attribution

- [Alex Gu, original proof and checker, pinned commit](https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/c9a9682a9bdf9cbc73a839953d35ef35eee84a81/lebesgue-universal-cover), MIT.
- [Reid Ryo Kawane, original independent replay, pinned commit](https://github.com/mrsoarer-rgb/optimization-constants-replays/tree/06cf8e137608086f6bec1314662759cbb8b6d1f5/c13b-gu2026), Apache-2.0.
- The outer geometry follows Pál, Sprague, Baez–Bagdasaryan–Gibbs,
  and [Gibbs 2018](https://arxiv.org/abs/1810.10089), as in Gu's proof.
- [Tao registry entry](https://teorth.github.io/optimizationproblems/constants/13b.html).
