import GEKeySmoothedCap
import GEKeyEventLimit
import GEKeyBornTransport
import GEKeyExactRate

namespace Nightfall.GEv6.FullRank
open Matrix Filter Finset Nightfall.GEv6
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

theorem all_copy_psd_event_cap (ρ : Sq (I × J)) (hρ : ρ.PosSemidef) (htρ : ρ.trace = 1)
    (hm : quantumMaximalCorrelation ρ < 1) :
    ∃ m : ℝ, m < 1 ∧ ∀ (n : ℕ) (K : Type) [Fintype K] [DecidableEq K]
        (E : K → Sq (Fin n → I)) (F : K → Sq (Fin n → J)),
      (∀ k, (E k).PosSemidef) → (∀ k, (F k).PosSemidef) →
      (∑ k, E k = 1) → (∑ k, F k = 1) → ∀ S : Finset K,
        RawEventCap (bornKeyLaw (tensorCopies ρ n) E F) S m := by
  let σ := mixedUnitDensity (I × J)
  obtain ⟨d,hd,hdom⟩ := mixed_unit_density_dominates ρ hρ
  let m := max (quantumMaximalCorrelation ρ) (d/(1+d))
  have hmed : d/(1+d) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨m, max_lt hm hmed, ?_⟩
  intro n K _ _ E F hE hF e f S
  apply limit_raw_event_cap ρ σ n E F S m
  intro t ht ht1
  let τ := stateMix ρ σ t
  have hτ : τ.PosDef := state_mix_posDef ρ σ hρ mixed_unit_density_posDef t ht ht1
  have htτ : τ.trace = 1 := state_mix_trace_one ρ σ htρ mixed_unit_density_trace_one t
  have htn := tensorCopies_posDef hτ n
  have htt := tensor_copies_trace_one τ htτ n
  obtain ⟨hμ,_,hcov⟩ := physical_all_copy_centered_covariance τ hτ htτ
  have hsmall := smoothed_maximal_correlation_le ρ hρ htρ d hd hdom t ht ht1
  have hevent := born_key_event_cap (tensorCopies τ n) htn htt
    (quantumMaximalCorrelation τ) hμ (hcov n) E F hE hF e f S
  have hr := (raw_event_cap_iff (bornKeyLaw (tensorCopies τ n) E F) S
    (quantumMaximalCorrelation τ) _ _).mpr hevent
  exact raw_event_mono_cap _ _ hr hsmall

theorem born_psd_key_law_nonnegative {K : Type} [Fintype K] [DecidableEq K]
    (n : ℕ) (ρ : Sq (I × J)) (hρ : ρ.PosSemidef)
    (E : K → Sq (Fin n → I)) (F : K → Sq (Fin n → J))
    (hE : ∀ k, (E k).PosSemidef) (hF : ∀ k, (F k).PosSemidef) (z : K × K) :
    0 ≤ bornKeyLaw (tensorCopies ρ n) E F z :=
  (RCLike.nonneg_iff.mp (born_psd_pair_nonnegative (tensor_copies_psd hρ n)
    ((hE z.1).kronecker (hF z.2)))).1

/-- Exact operational obstruction, with the frozen manuscript's liminf
criterion and local measurements on the actual collective copy spaces. -/
theorem psd_no_positive_key_rate_of_subunit_maxcorr
    (ρ : Sq (I × J)) (hρ : ρ.PosSemidef) (htρ : ρ.trace = 1)
    (hm : quantumMaximalCorrelation ρ < 1)
    (K : ℕ → Type) [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (E : ∀ n, K n → Sq (Fin n → I)) (F : ∀ n, K n → Sq (Fin n → J))
    (hE : ∀ n k, (E n k).PosSemidef) (hF : ∀ n k, (F n k).PosSemidef)
    (e : ∀ n, ∑ k, E n k = 1) (f : ∀ n, ∑ k, F n k = 1)
    (r b : ℝ) (hr : 0 < r) (hb : 0 < b)
    (hsize : ∀ᶠ n : ℕ in atTop, (Fintype.card (K n) : ℝ) ≤ (2:ℝ)^(b*n))
    (hrate : r ≤ Filter.liminf (fun n : ℕ =>
      (entropy (leftKeyLaw (bornKeyLaw (tensorCopies ρ n) (E n) (F n))) /
        Real.log 2) / (n:ℝ)) atTop) :
    ¬ Tendsto (fun n => keyMismatch (bornKeyLaw (tensorCopies ρ n) (E n) (F n)))
      atTop (nhds 0) := by
  let q := fun n => bornKeyLaw (tensorCopies ρ n) (E n) (F n)
  let H := fun n => entropy (leftKeyLaw (q n)) / Real.log 2
  have hn n : ∑ z, q n z = 1 := born_key_law_normalized _ (tensor_copies_trace_one ρ htρ n)
    (E n) (F n) (e n) (f n)
  have hq n := born_psd_key_law_nonnegative n ρ hρ (E n) (F n) (hE n) (hF n)
  have hH n : 0 ≤ H n := div_nonneg
    (normalized_finite_entropy_nonnegative _
      (left_key_law_nonneg (q n) (hq n)) ((left_key_law_total (q n)).trans (hn n)))
    (Real.log_pos (by norm_num)).le
  have hr' := entropy_rate_eventual_of_liminf H hH r hr hrate
  have hs' := hsize.mono (fun n h =>
    alphabet_exp_bound_implies_log_bound (Fintype.card (K n)) (b*n) h (by positivity))
  obtain ⟨m,hm1,hcap⟩ := all_copy_psd_event_cap ρ hρ htρ hm
  apply no_vanishing_error_with_event_cap K q hq hn (r/2) b m
    (by positivity) hb hm1 hs' hr'
  exact Filter.Eventually.of_forall (fun n S =>
    (raw_event_cap_iff (q n) S m (hq n) (hn n)).mp
      (hcap n (K n) (E n) (F n) (hE n) (hF n) (e n) (f n) S))

end
end Nightfall.GEv6.FullRank
