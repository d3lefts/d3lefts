import SpectralRestorationLossDegree

/-! Error-target and source-proxy endpoints of weighted restoration.
The uniform-cube influence law remains the explicit mathematical premise;
previous certified papers are not recompiled. -/
set_option maxHeartbeats 8000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem riskCap_pos (d : ℕ) : 0 < riskCap d := by
  unfold riskCap
  split_ifs <;> norm_num

theorem weighted_risk_target (K B k e tau : ℝ) (t : ℕ)
    (hK : 0 < K) (hB : 0 < B) (hk : 0 < k) (he : 0 < e) (htau : 0 < tau)
    (ht : (K/tau)^e ≤ B+e*k*(t:ℝ)) :
    K*(B+e*k*(t:ℝ))^(-1/e) ≤ tau := by
  have hpos : 0 < K/tau := div_pos hK htau
  have hpow : 0 < (K/tau)^e := Real.rpow_pos_of_pos hpos _
  have hneg : -1/e ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) he.le
  have hle := Real.rpow_le_rpow_of_nonpos hpow ht hneg
  have hmul := mul_le_mul_of_nonneg_left hle hK.le
  have heq : ((K/tau)^e)^(-1/e)=tau/K := by
    rw [← Real.rpow_mul hpos.le]
    have h : e*(-1/e)=(-1:ℝ) := by field_simp
    rw [h,Real.rpow_neg_one]
    field_simp
  rw [heq] at hmul
  calc
    _ ≤ K*(tau/K) := hmul
    _ = tau := by field_simp

noncomputable def targetRounds (K B k e tau : ℝ) : ℕ :=
  ⌈max 0 (((K/tau)^e-B)/(e*k))⌉₊

theorem targetRounds_spec (K B k e tau : ℝ)
    (hK : 0 < K) (hB : 0 < B) (hk : 0 < k) (he : 0 < e) (htau : 0 < tau) :
    K*(B+e*k*(targetRounds K B k e tau:ℝ))^(-1/e) ≤ tau := by
  apply weighted_risk_target K B k e tau _ hK hB hk he htau
  have hh : ((K/tau)^e-B)/(e*k) ≤ (targetRounds K B k e tau:ℝ) := by
    exact (le_max_right _ _).trans (Nat.le_ceil _)
  have h := (div_le_iff₀ (mul_pos he hk)).mp hh
  linarith only [h, show (targetRounds K B k e tau:ℝ)*(e*k) =
    e*k*(targetRounds K B k e tau:ℝ) by ring]

noncomputable def simpleRounds (K k e tau : ℝ) : ℕ :=
  ⌈(K/tau)^e/(e*k)⌉₊

theorem simpleRounds_spec (K B k e tau : ℝ)
    (hK : 0 < K) (hB : 0 < B) (hk : 0 < k) (he : 0 < e) (htau : 0 < tau) :
    K*(B+e*k*(simpleRounds K k e tau:ℝ))^(-1/e) ≤ tau := by
  apply weighted_risk_target K B k e tau _ hK hB hk he htau
  have hh : (K/tau)^e/(e*k) ≤ (simpleRounds K k e tau:ℝ) := Nat.le_ceil _
  have h := (div_le_iff₀ (mul_pos he hk)).mp hh
  linarith only [h,hB,show (simpleRounds K k e tau:ℝ)*(e*k)=e*k*(simpleRounds K k e tau:ℝ) by ring]

/-- Target form with the exact ceiling budget, a single source-oblivious
tree, and risk at most tau under every C-invariant probability law. -/
theorem weighted_restoration_target
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hmcap : m ≤ if d=2 then 4 else 3)
    (hdeg : degreeLE a d) (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c rho tau : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha) (htau : 0 < tau)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c) (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι,(dualRank (annihilator C) A:ℝ) ≤ rho*A.card) :
    let t := targetRounds (riskCap d) (((d:ℝ)/4)^(-(alpha-1))) (a0/(d:ℝ)^alpha) (alpha-1) tau
    ∃ T : QueryTree ι,
      (∀ x,(T.queries x:ℝ) ≤ (t:ℝ)/(1-c*rho) ∧ T.queries x ≤ Fintype.card ι ∧
        0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι→ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  dsimp only
  let B := ((d:ℝ)/4)^(-(alpha-1))
  let k := a0/(d:ℝ)^alpha
  let e := alpha-1
  let t := targetRounds (riskCap d) B k e tau
  obtain ⟨T,hT,hr⟩ := weighted_adaptive_spectral_restoration C a d m t hd hm hmcap hdeg hbounded
    a0 alpha c rho ha0 halpha hlaw hc1 hc2 hc3 hslack hdensity
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hk : 0 < k := div_pos ha0 (Real.rpow_pos_of_pos hd' _)
  have he : 0 < e := by dsimp [e]; linarith
  refine ⟨T,hT,?_⟩
  intro p hp0 hp1 hpC
  exact (hr p hp0 hp1 hpC).trans (targetRounds_spec _ B k e tau (riskCap_pos d) hb hk he htau)

theorem quadratic_weighted_sixfold
    (C : Submodule K (Word ι)) (a : Coeff ι) (hdeg : degreeLE a 2)
    (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (tau : ℝ) (htau : 0 < tau)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2)
    (hdensity : ∀ A : Finset ι,(dualRank (annihilator C) A:ℝ) ≤ (1/3:ℝ)*A.card) :
    ∃ T : QueryTree ι,
      (∀ x,T.queries x ≤ 6*⌈210.84/tau⌉₊ ∧ T.queries x ≤ Fintype.card ι ∧
        0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι→ℝ,(∀ x,0 ≤ p x) → (∑ x,p x)=1 → invariantMass C p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  let t : ℕ := ⌈210.84/tau⌉₊
  obtain ⟨T,hT,hr⟩ := weighted_adaptive_spectral_restoration C a 2 4 t
    (by decide) (by decide) (by decide) hdeg hbounded
    (4/105.42) 2 (5/2) (1/3) (by norm_num) (by norm_num) hlaw
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdensity
  refine ⟨T,?_,?_⟩
  · intro x
    have hh := (hT x).1
    have hmul : (T.queries x:ℝ) ≤ 6*(t:ℝ) := by
      norm_num at hh
      linarith
    exact ⟨by exact_mod_cast hmul,(hT x).2⟩
  · intro p hp0 hp1 hpC
    have hh := hr p hp0 hp1 hpC
    have he : ((2:ℝ)/4)^(-(2-1:ℝ))=2 := by norm_num [Real.rpow_neg_one]
    have hden : (0:ℝ) < 2+(t:ℝ)/105.42 := by positivity
    have hb : (210.84/tau:ℝ) ≤ t := Nat.le_ceil _
    have hpay := (div_le_iff₀ htau).mp hb
    have hrate : (2:ℝ)/(2+(t:ℝ)/105.42) ≤ tau := by
      apply (div_le_iff₀ hden).2
      nlinarith [hpay]
    have heq : riskCap 2*(((2:ℝ)/4)^(-(2-1:ℝ))+
          (2-1:ℝ)*((4/105.42:ℝ)/(2:ℝ)^((2:ℝ)))*(t:ℝ))^(-1/(2-1:ℝ)) =
          2/(2+(t:ℝ)/105.42) := by
      norm_num [riskCap, Real.rpow_two, Real.rpow_neg_one, div_eq_mul_inv] <;> ring
    rw [heq] at hh
    exact hh.trans hrate

theorem weighted_proxy_target
    (C : Submodule K (Word ι)) (a : Coeff ι) (d m Q : ℕ)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hmcap : m ≤ if d=2 then 4 else 3)
    (hdeg : degreeLE a d) (hbounded : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c rho tau eta : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha) (htau : 0 < tau)
    (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hc3 : ((3*d-1:ℕ):ℝ) ≤ 2*c) (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι,(dualRank (annihilator C) A:ℝ) ≤ rho*A.card)
    (hQ : (targetRounds (riskCap d) (((d:ℝ)/4)^(-(alpha-1))) (a0/(d:ℝ)^alpha) (alpha-1) tau:ℝ)/(1-c*rho) ≤ Q) :
    ∃ T : QueryTree ι,
      (∀ x,T.queries x ≤ Q ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p q : Word ι→ℝ,(∀ x,0 ≤ q x) → (∑ x,q x)=1 → invariantMass C q →
        LowDegreeDiscrepancy p q (max (2*d) (d+Q)) eta →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau+eta := by
  obtain ⟨T,hT,hr⟩ := weighted_restoration_target C a d m hd hm hmcap hdeg hbounded
    a0 alpha c rho tau ha0 halpha htau hlaw hc1 hc2 hc3 hslack hdensity
  have hqueries (x : Word ι) : T.queries x ≤ Q := by
    exact_mod_cast (hT x).1.trans hQ
  refine ⟨T,fun x => ⟨hqueries x,(hT x).2.2⟩,?_⟩
  intro p q hq0 hq1 hqC hdisc
  exact tree_loss_transfer a d Q hdeg T hqueries hbounded
    (fun x => (hT x).2.2) p q tau eta (hr q hq0 hq1 hqC) hdisc

#print axioms weighted_risk_target
#print axioms targetRounds_spec
#print axioms simpleRounds_spec
#print axioms weighted_restoration_target
#print axioms quadratic_weighted_sixfold
#print axioms weighted_proxy_target
end Nightfall.AdaptiveSpectralRestoration
