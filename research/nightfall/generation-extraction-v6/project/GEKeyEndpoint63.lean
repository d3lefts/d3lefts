import GEKeyAllCopies
import GEKeyBornTransport

namespace Nightfall.GEv6.FullRank
open Matrix Filter Finset Nightfall.GEv6
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

/-- Actual protocols are local POVMs on the entire respective copy space.
The key alphabets and both POVMs may vary arbitrarily with the copy count. -/
theorem full_rank_positive_rate_key_error_floor
    (ρ : Sq (I × J)) (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (K : ℕ → Type) [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (E : ∀ n, K n → Sq (Fin n → I)) (F : ∀ n, K n → Sq (Fin n → J))
    (hE : ∀ n k, (E n k).PosSemidef) (hF : ∀ n k, (F n k).PosSemidef)
    (e : ∀ n, ∑ k, E n k = 1) (f : ∀ n, ∑ k, F n k = 1)
    (r b : ℝ) (hr : 0 < r) (hb : 0 < b)
    (hsize : ∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (K n) : ℝ) / Real.log 2 ≤ b*n)
    (hrate : ∀ᶠ n : ℕ in atTop, (n : ℝ)*r ≤
      entropy (leftKeyLaw (bornKeyLaw (tensorCopies ρ n) (E n) (F n))) / Real.log 2) :
    ∃ d > 0, ∀ᶠ n : ℕ in atTop, d ≤ keyMismatch (bornKeyLaw (tensorCopies ρ n) (E n) (F n)) := by
  let q := fun n => bornKeyLaw (tensorCopies ρ n) (E n) (F n)
  have hq n := born_key_law_nonnegative (tensorCopies ρ n)
    (tensorCopies_posDef hρ n) (E n) (F n) (hE n) (hF n)
  have hn n := born_key_law_normalized (tensorCopies ρ n)
    (tensor_copies_trace_one ρ ht n) (E n) (F n) (e n) (f n)
  let m := quantumMaximalCorrelation ρ
  obtain ⟨hm0,hm1,hm⟩ := physical_all_copy_centered_covariance ρ hρ ht
  let γ := min (1/3 : ℝ) (r/(2*b))
  let d := min (γ/2) ((1-m)*γ*(1-γ))
  have hg : 0 < γ := lt_min (by norm_num) (by positivity)
  have hg3 : γ ≤ 1/3 := min_le_left _ _
  have hd : 0 < d := lt_min (by positivity)
    (mul_pos (mul_pos (by linarith) hg) (by linarith))
  have hlarge : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (1:ℝ) ≤ n*r/2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2/r)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn'
    have hNn : N ≤ n := (le_max_left _ _).trans hn'
    have hnr : 2/r < (n:ℝ) := hN.trans_le (by exact_mod_cast hNn)
    have hmul := (div_lt_iff₀ hr).mp hnr
    exact ⟨by omega, by linarith⟩
  refine ⟨d,hd,?_⟩
  filter_upwards [hsize, hrate, hlarge] with n hs hrt hbig
  have hpos : (0:ℝ) < n := by exact_mod_cast hbig.1
  have hsmall : (0:ℝ)+1 ≤ n*r/2 := by simpa using hbig.2
  have hr' : (n:ℝ)*r-0 ≤ entropy (leftKeyLaw (q n)) / Real.log 2 := by
    simpa [q] using hrt
  apply positive_rate_joint_key_mismatch (q n) (hq n) (hn n)
    n r b 0 m hpos hr hb hm1 hs hr' hsmall
  intro S
  exact born_key_event_cap (tensorCopies ρ n) (tensorCopies_posDef hρ n)
    (tensor_copies_trace_one ρ ht n) m hm0 (hm n) (E n) (F n)
    (hE n) (hF n) (e n) (f n) S

theorem full_rank_no_vanishing_key_error
    (ρ : Sq (I × J)) (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (K : ℕ → Type) [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (E : ∀ n, K n → Sq (Fin n → I)) (F : ∀ n, K n → Sq (Fin n → J))
    (hE : ∀ n k, (E n k).PosSemidef) (hF : ∀ n k, (F n k).PosSemidef)
    (e : ∀ n, ∑ k, E n k = 1) (f : ∀ n, ∑ k, F n k = 1)
    (r b : ℝ) (hr : 0 < r) (hb : 0 < b)
    (hsize : ∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (K n) : ℝ) / Real.log 2 ≤ b*n)
    (hrate : ∀ᶠ n : ℕ in atTop, (n : ℝ)*r ≤
      entropy (leftKeyLaw (bornKeyLaw (tensorCopies ρ n) (E n) (F n))) / Real.log 2) :
    ¬ Tendsto (fun n => keyMismatch (bornKeyLaw (tensorCopies ρ n) (E n) (F n))) atTop (nhds 0) := by
  obtain ⟨d,hd,hfloor⟩ := full_rank_positive_rate_key_error_floor ρ hρ ht K E F hE hF e f
    r b hr hb hsize hrate
  intro hlim
  have hless := (tendsto_order.1 hlim).2 d hd
  have hbad : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [hfloor,hless] with n h₁ h₂
    exact (not_lt_of_ge h₁) h₂
  exact hbad.exists.elim (fun _ h => h)
end
end Nightfall.GEv6.FullRank
