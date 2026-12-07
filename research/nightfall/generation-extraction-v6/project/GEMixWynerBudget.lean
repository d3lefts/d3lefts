import GEMixWynerRisk

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.Route1Polylog
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
open Classical
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem wyner_gen_nonneg_actual (ν : (ι → Bool) → ℝ)
    (hν0 : ∀ z, 0 ≤ ν z) (hν1 : ∑ z, ν z = 1) : 0 ≤ wynerGen ν := by
  rw [← wynerCI_eq_wynerGen]
  apply le_csInf (wynerSet_nonempty ν hν0 hν1)
  rintro a ⟨k,w,Q,hw0,hw1,hQ0,hQ1,hν,rfl⟩
  have hk : 0 < k := by
    by_contra! h
    have h0 : k = 0 := by omega
    subst k
    simp at hw1
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have h := info_nonneg Q hQ0 hQ1 (Fintype.card ι) ∅ w (by simp) hw0
  exact (info_empty Q w) ▸ h

def quadraticWynerK : ℝ := Real.pi ^ 2 * ((2 : ℕ) : ℝ)^2 / 2
def quadraticWynerA (τ s : ℝ) : ℝ :=
  quadraticWynerK / (2 * gam 2 τ) +
    s / (etaC 2 τ ^ 2 * w0C quadraticWynerK 2 τ)
def quadraticWynerC : ℝ :=
  quadraticWynerK / (2 * gam 2 1) +
    ((2048 : ℝ)^2 * (16 * quadraticWynerK)) / (gam 2 1)^3

theorem quadratic_wyner_A_bound (τ s : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hs : 0 ≤ s) :
    quadraticWynerA τ s ≤ quadraticWynerC * (1+s) / τ^11 := by
  let K := quadraticWynerK
  let c := gam 2 1
  let g := gam 2 τ
  have hK : 0 < K := by dsimp [K,quadraticWynerK]; positivity
  have hc : 0 < c := gam_pos 2 1 (by norm_num)
  have hg : 0 < g := gam_pos 2 τ hτ
  have hcg : c * τ^3 ≤ g := quadratic_gamma_lower τ hτ hτ1
  have ht8 : τ^8 ≤ 1 := pow_le_one₀ hτ.le hτ1
  have ht113 : τ^11 ≤ τ^3 := by
    rw [show 11 = 3+8 by decide, pow_add]
    exact mul_le_of_le_one_right (by positivity) ht8
  have hfirst : K / (2*g) ≤ (K / (2*c)) / τ^11 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left hK.le (by positivity)
    calc
      _ ≤ 2 * (c * τ^3) := by
        have h := mul_le_mul_of_nonneg_left ht113 (show 0 ≤ 2*c by positivity)
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hcg (by norm_num)
  have hg3 : (c * τ^3)^3 ≤ g^3 :=
    pow_le_pow_left₀ (by positivity) hcg 3
  have hprod : c^3 * τ^11 ≤ g^3 := by
    calc
      _ = (c * τ^3)^3 * τ^2 := by ring
      _ ≤ (c * τ^3)^3 := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hτ.le hτ1)
      _ ≤ _ := hg3
  let B : ℝ := (2048 : ℝ)^2 * (16*K)
  have hB : 0 < B := by dsimp [B]; positivity
  have hden : etaC 2 τ ^ 2 * w0C K 2 τ = g^3 / B := by
    dsimp [etaC,w0C,B,g]
    norm_num
    ring
  have hsecond : s / (etaC 2 τ ^ 2 * w0C K 2 τ) ≤ (B/c^3) * s / τ^11 := by
    rw [hden, div_div_eq_mul_div]
    calc
      _ ≤ (s*B)/(c^3*τ^11) := div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      _ = _ := by ring
  change K / (2*g) + s / (etaC 2 τ ^ 2 * w0C K 2 τ) ≤
    (K/(2*c)+B/c^3) * (1+s) / τ^11
  apply (add_le_add hfirst hsecond).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : 0 ≤ (K/(2*c))*s := by positivity
  have h2 : 0 ≤ B/c^3 := by positivity
  nlinarith

theorem quadratic_wyner_polynomial_budget (ν : (ι → Bool) → ℝ)
    (hν0 : ∀ z, 0 ≤ ν z) (hν1 : ∑ z, ν z = 1) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ q : ℕ, oneQuerySignRiskAt ν η q ∧
      (q : ℝ) ≤ (4*(8:ℝ)^11*quadraticWynerC*2+2)*(1+wynerGen ν)/η^23 := by
  let τ := η^2/8
  let ε := Real.sqrt (η/2)
  let s := wynerGen ν + 1
  have hW := wyner_gen_nonneg_actual ν hν0 hν1
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs : wynerGen ν < s := by dsimp [s]; linarith
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by dsimp [τ]; nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε2 : ε^2 = η/2 := Real.sq_sqrt (by positivity)
  have hC : 0 < quadraticWynerC := by
    unfold quadraticWynerC quadraticWynerK
    have hc := gam_pos 2 1 (by norm_num : (0:ℝ)<1)
    positivity
  let L := 4 * (8:ℝ)^11 * quadraticWynerC * 2 * (1+wynerGen ν) / η^23
  have hL : 0 < L := by dsimp [L]; positivity
  let q := ⌈L⌉₊ + 1
  have hq : 0 < q := by dsimp [q]; omega
  have hLq : L ≤ (q : ℝ) := by
    dsimp [q]
    push_cast
    linarith [Nat.le_ceil L]
  refine ⟨q, ?_, ?_⟩
  · apply quadratic_wyner_risk_admitted ν hν0 hν1 τ hτ hτ1 ε hε q hq s hs η
    change quadraticWynerA τ s / (q:ℝ) + τ / ε^2 + ε^2 ≤ η
    have hA : quadraticWynerA τ s ≤ L*(η/4) := by
      apply (quadratic_wyner_A_bound τ s hτ hτ1 hs0).trans
      have hη23 : η^23 ≠ 0 := pow_ne_zero _ hη.ne'
      have hτ11 : τ^11 ≠ 0 := pow_ne_zero _ hτ.ne'
      have hi : quadraticWynerC * (1+s) / τ^11 ≤
          quadraticWynerC * (2*(1+wynerGen ν)) / τ^11 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hC.le
        dsimp [s]
        linarith
      refine hi.trans (le_of_eq ?_)
      dsimp [L,τ]
      field_simp
      <;> ring
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have hdiv : quadraticWynerA τ s / (q:ℝ) ≤ η/4 := by
      apply (div_le_iff₀ hq').mpr
      exact hA.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hLq (show 0 ≤ η/4 by positivity))
    have htail : τ/(η/2) = η/4 := by dsimp [τ]; field_simp; ring
    rw [hε2, htail]
    linarith
  · have hceil : (q : ℝ) ≤ L+2 := by
      dsimp [q]
      push_cast
      linarith [Nat.ceil_lt_add_one hL.le]
    apply hceil.trans
    have hm : (1:ℝ) ≤ (1+wynerGen ν)/η^23 := by
      rw [le_div_iff₀ (by positivity),one_mul]
      linarith [pow_le_one₀ hη.le hη1 (n := 23)]
    dsimp [L]
    rw [add_mul,add_div]
    have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (2:ℝ) by norm_num)
    rw [mul_one, ← mul_div_assoc] at hm2
    exact add_le_add_left hm2 _

end
end Nightfall.GEv6.Mix
