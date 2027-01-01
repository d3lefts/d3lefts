# v21 verification

Lean source:
```lean
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Nightfall.V21

/-- Two marked rows isolate the chosen Frobenius class. -/
theorem paired_coefficient (a b ξ : ℂ) :
    (a + b) - (a + ξ * b) = (1 - ξ) * b := by ring

/-- A difference outside a submodule forces one of the candidate rows outside. -/
theorem one_row_outside {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (u v : V) (h : u - v ∉ S) :
    u ∉ S ∨ v ∉ S := by
  by_contra hn
  push Not at hn
  exact h (S.sub_mem hn.1 hn.2)

/-- A finite weighted spectral statistic has inverse-width leverage. -/
theorem weighted_mass_bound {ι : Type*} (s : Finset ι)
    (a w : ι → ℂ) (D H : ℝ) (_hH : 0 < H)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ D / H) :
    ‖∑ i ∈ s, a i * w i‖ ≤ D / H * ∑ i ∈ s, ‖a i‖ := by
  calc
    ‖∑ i ∈ s, a i * w i‖ ≤ ∑ i ∈ s, ‖a i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (D / H) * ‖a i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, mul_comm ‖a i‖]
      exact mul_le_mul_of_nonneg_right (hw i hi) (norm_nonneg _)
    _ = D / H * ∑ i ∈ s, ‖a i‖ := by rw [Finset.mul_sum]

/-- A measured lower norm bound plus inverse-width leverage gives the frame. -/
theorem frame_mass (H D σ x m : ℝ) (hH : 0 < H) (hD : 0 < D)
    (h : σ * x ≤ D / H * m) :
    (σ / D) * H * x ≤ m := by
  have hm : σ * x * H ≤ D * m := by
    have hh := mul_le_mul_of_nonneg_right h hH.le
    calc
      σ * x * H ≤ D / H * m * H := hh
      _ = D * m := by field_simp
  apply (mul_le_mul_iff_right₀ hD).mp
  calc
    D * ((σ / D) * H * x) = σ * x * H := by field_simp
    _ ≤ D * m := hm

/-- Half-distance uniqueness for any norm, with no bound on codewords. -/
theorem half_distance_unique {E : Type*} [SeminormedAddCommGroup E]
    (x y z : E) (d : ℝ) (hxy : d ≤ ‖x - y‖)
    (hx : ‖x - z‖ < d / 2) (hy : ‖z - y‖ < d / 2) : False := by
  have h : x - y = (x - z) + (z - y) := by abel
  have ht := norm_add_le (x - z) (z - y)
  rw [← h] at ht
  linarith

/-- Positive and negative mass both inherit a linear bound if net mass is small. -/
theorem two_sided_mass (p n L : ℝ)
    (hT : L ≤ p + n) (hnet₁ : p - n ≤ L / 2)
    (hnet₂ : n - p ≤ L / 2) : L / 4 ≤ p ∧ L / 4 ≤ n := by
  constructor <;> linarith

/-- For a rowwise error, the magnitude of the desired class cannot disappear. -/
theorem paired_frame (u v u' v' b ξ : ℂ) (e M : ℝ)
    (hb : u - v = (1 - ξ) * b)
    (hξ : 1 ≤ ‖1 - ξ‖)
    (hbM : M ≤ ‖b‖)
    (hu : ‖u - u'‖ ≤ e) (hv : ‖v - v'‖ ≤ e) :
    M - 2 * e ≤ ‖u' - v'‖ := by
  have h₁ : M ≤ ‖u - v‖ := by
    rw [hb, norm_mul]
    calc
      M ≤ ‖b‖ := hbM
      _ = 1 * ‖b‖ := by ring
      _ ≤ ‖1 - ξ‖ * ‖b‖ := mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
  have h₂ : u - v = (u - u') + (u' - v') + (v' - v) := by ring
  have h₃ : ‖u - v‖ ≤ ‖u - u'‖ + ‖u' - v'‖ + ‖v' - v‖ := by
    rw [h₂]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [norm_sub_rev v' v] at h₃
  linarith

/-- Positive real part of the reciprocal kernel denominator. -/
theorem reciprocal_re_positive (z : ℂ) (h : 0 < z.re) :
    0 < (z⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.mpr (by
    intro hz
    simp [hz] at h))

/-- A positive-weight discrepancy transfers both lower bounds to occurrence counts. -/
theorem two_sided_occurrences (P N p n H D L : ℝ)
    (hH : 0 < H) (hD : 0 < D)
    (ht : L ≤ P + N) (hpnet : P - N ≤ L/2) (hnnet : N - P ≤ L/2)
    (hp : P ≤ D/H*p) (hn : N ≤ D/H*n) :
    (L/4/D)*H ≤ p ∧ (L/4/D)*H ≤ n := by
  have ht' := two_sided_mass P N L ht hpnet hnnet
  constructor
  · have h := frame_mass H D (L/4) 1 p hH hD (by simpa using ht'.1.trans hp)
    simpa using h
  · have h := frame_mass H D (L/4) 1 n hH hD (by simpa using ht'.2.trans hn)
    simpa using h

/-- The exact pole-free strip-to-prime normalization: sqrt(p) cosh(log(p)/2). -/
theorem prime_weight (r p : ℝ) (hr : 0 < r) (hp : r*r=p) :
    1 / (r * ((r + 1/r)/2)) = 2 / (p+1) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have heq : r * ((r + 1/r)/2) = (p+1)/2 := by
    rw [← hp]
    field_simp
  rw [heq]
  have h : p + 1 ≠ 0 := by rw [←hp]; positivity
  field_simp

/-- Arbitrarily large prime signal can dominate either sign of a finite conductor term. -/
theorem two_phase_signal (C P e M : ℝ) (h : |C| + M + e ≤ P)
    (he : 0 ≤ e) : C - P + e ≤ -M ∧ M ≤ C + P - e := by
  have h₁ : C ≤ |C| := le_abs_self C
  have h₂ : -C ≤ |C| := neg_le_abs C
  constructor <;> linarith

#print axioms prime_weight
#print axioms two_phase_signal
#print axioms reciprocal_re_positive
#print axioms two_sided_occurrences
#print axioms paired_coefficient
#print axioms one_row_outside
#print axioms weighted_mass_bound
#print axioms frame_mass
#print axioms half_distance_unique
#print axioms two_sided_mass
#print axioms paired_frame

end Nightfall.V21
```

Replay receipt:
```text
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lean build: passed
Kernel replay: passed (exit 0)
4c1509328d30a66f3ae490f66c0d9d8f81a5578386626550146880bbacc6630e  Frame.lean
e930f0cf6c9d7e14fcc906cc0833096f5e7979c7a4370969d18e51fca12edc16  Frame.olean
93b6a25b604a6454f6e17af9e7a45c036f2cc9d8289ecd3cacabdc271c559587  build.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  kernel.log
293a86d40a74160dca9cab5f26520e19f2e39cbf460b4110e762792eaab2c036  audit.py
a8c9a809d36018173be3de1e36bc6c096cb53b1d65e07700d9d934ce67f88e89  audit.json
b7487463f36999837109dc7f2eb0a3f578881e779fdba4084e5253ae12c69b88  THEOREM.md
Frame.lean:121:5: warning: Variable name `he` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _he

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'Nightfall.V21.prime_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.two_phase_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.reciprocal_re_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.two_sided_occurrences' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.paired_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.one_row_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.weighted_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.frame_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.half_distance_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.two_sided_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.paired_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Exact finite audit:
```python
"""Exact finite-model checks and separate floating kernel spot tests, not an L-zero computation."""
import itertools, json, math
from fractions import Fraction as F
import sympy as sp
# Gaussian rationals: tag 0 or phase i. Difference is nonzero. Abstract greedy row test
# works independently of primitive order; actual theorem uses an odd root of unity.
I=sp.I
checks=0
# exact rank-outside greedy with arbitrary background rows and a full new target basis
for r in range(1,5):
    for j in range(r):
        prior=sp.eye(r)[:j,:]
        target=sp.eye(r)[j,:]
        for bg in itertools.product((-1,0,1),repeat=r):
            A=sp.Matrix(1,r,bg)
            u=A+target; v=A+I*target
            assert prior.col_join(u).rank()>j or prior.col_join(v).rank()>j
            checks+=1
# Paired Frobenius table for S3: normal classes 1, transposition, 3-cycle.
tab=sp.Matrix([[1,1,2],[1,-1,0],[1,1,-1]])
assert tab.det()!=0
for c in range(3):
    for bg in itertools.product(range(-2,3),repeat=3):
        B=sp.Matrix(1,3,bg)
        u=B+tab[c,:]; v=B+I*tab[c,:]
        assert (u-v)==(1-I)*tab[c,:]
        checks+=1
# Weighted mass inequalities and asymmetric counts, exact rational arithmetic.
mass_checks=0
for p,n,D,H in itertools.product(range(9),range(9),range(1,5),range(1,5)):
    P=F(D*p,H); N=F(D*n,H)
    L=P+N
    if abs(P-N)<=L/2:
        assert F(L*H,4*D)<=p and F(L*H,4*D)<=n
        mass_checks+=1
# Exact dyadic tail constants at all n>=4 tested on a broad range.
tail_checks=0
for n in range(4,205,2):
    q=F(1,2**(n-1))
    assert 1/(1-q)<=F(8,7)
    assert 1/(1-q)**2<=F(64,49)
    tail_checks+=2
# Float check positivity and upper/tail inverse-width bounds for sech kernel.
import cmath
k=.5
C=2/(k*math.cos(k))
pos_checks=0
for a in (-1,-.5,-.1,0,.1,.5,1):
    for y in (0,.01,.25,1,2,8,20,50,100):
        z=1/cmath.cos(k*complex(a,y))
        assert z.real>0
        assert abs(z)<=2/math.cos(k)*math.exp(-k*y)*(1+1e-12)
        pos_checks+=1
# Riesz product exponents as exact rational numbers; no mixed prime-power hits.
riesz_checks=0
primes=(2,3,5,7,11,13,17,19)
labels={}
for e in itertools.product((-1,0,1),repeat=len(primes)):
    v=F(1)
    for p,k in zip(primes,e): v*=F(p)**k
    assert v not in labels
    labels[v]=e
    if v.denominator==1 and v.numerator>1:
        if sp.factorint(v.numerator).__len__()==1:
            assert sum(abs(k) for k in e)==1 and sum(e)==1
    riesz_checks+=1
print(json.dumps(dict(exact_riesz_frequency_checks=riesz_checks,exact_rank_and_tag_checks=checks,
    exact_two_sided_mass_checks=mass_checks,exact_tail_checks=tail_checks,
    floating_reciprocal_kernel_spot_checks=pos_checks,
    note="No automorphic analytic theorem is inferred from finite examples or numerical spots."),indent=2))
```

Audit output:
```json
{
  "exact_riesz_frequency_checks": 6561,
  "exact_rank_and_tag_checks": 801,
  "exact_two_sided_mass_checks": 816,
  "exact_tail_checks": 202,
  "floating_reciprocal_kernel_spot_checks": 63,
  "note": "No automorphic analytic theorem is inferred from finite examples or numerical spots."
}
```
