import DSBasic

/-! Theorem DS(a): every phase memory needs marginals of order at least the
minimum distance. -/
namespace Nightfall.DistanceSaturation

open Nightfall.GBC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem psd_rankOne (a : Word ι → ℂ) : psd (fun x y => a x * star (a y) : Op ι) := by
  refine ⟨fun x y => ?_, fun v => ?_⟩
  · simp [mul_comm]
  · have h : (∑ x : Word ι, ∑ y : Word ι, star (v x) * (a x * star (a y)) * v y) =
        (∑ x : Word ι, star (v x) * a x) * star (∑ x : Word ι, star (v x) * a x) := by
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', star_star]
      ring
    rw [h, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

/-- The dephased state: the diagonal part of a matrix. -/
noncomputable def diagPart (M : Op ι) : Op ι := fun x y => if x = y then M x y else 0

theorem psd_diagPart_rankOne (a : Word ι → ℂ) :
    psd (diagPart (fun x y => a x * star (a y) : Op ι)) := by
  refine ⟨fun x y => ?_, fun v => ?_⟩
  · by_cases h : x = y
    · subst h
      simp [diagPart, mul_comm]
    · simp [diagPart, h, Ne.symm h]
  · have h : ∀ x : Word ι, (∑ y : Word ι,
        star (v x) * diagPart (fun x y => a x * star (a y) : Op ι) x y * v y) =
        ((Complex.normSq (star (v x) * a x) : ℝ) : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [← Complex.mul_conj, ← Complex.star_def, star_mul', star_star]
        simp only [diagPart, if_true]
        ring
      · intro y _ hy
        simp [diagPart, Ne.symm hy]
      · simp
    simp only [h, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _

theorem card_code (C : Code ι) [DecidablePred (fun x : Word ι => x ∈ C)] :
    (Finset.univ.filter (fun x : Word ι => x ∈ C)).card =
      2 ^ Module.finrank (ZMod 2) C := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)
  rw [Nat.card_zmod] at h
  rw [← h, ← Fintype.card_subtype, Nat.card_eq_fintype_card]

theorem amplitude_mul_star (C : Code ι) (ζ : Word ι → ℂ) (hζ : ∀ c ∈ C, ‖ζ c‖ = 1)
    {x : Word ι} (hx : x ∈ C) :
    phaseAmplitude C ζ x * star (phaseAmplitude C ζ x) =
      ((2 : ℂ) ^ Module.finrank (ZMod 2) C)⁻¹ := by
  have hz : ζ x * star (ζ x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ x hx]
    norm_num
  have hs : ((Real.sqrt (2 ^ Module.finrank (ZMod 2) C) : ℝ) : ℂ) *
      ((Real.sqrt (2 ^ Module.finrank (ZMod 2) C) : ℝ) : ℂ) =
      (2 : ℂ) ^ Module.finrank (ZMod 2) C := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hstar : star (((Real.sqrt (2 ^ Module.finrank (ZMod 2) C) : ℝ) : ℂ)⁻¹) =
      ((Real.sqrt (2 ^ Module.finrank (ZMod 2) C) : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [phaseAmplitude, if_pos hx]
  rw [star_mul', hstar, mul_mul_mul_comm, hz, mul_one, ← mul_inv, hs]

theorem density_phaseMemory (C : Code ι) (ζ : Word ι → ℂ) (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    density (phaseMemory C ζ) := by
  classical
  refine ⟨psd_rankOne _, ?_⟩
  have h : ∀ x : Word ι, phaseMemory C ζ x x =
      if x ∈ C then ((2 : ℂ) ^ Module.finrank (ZMod 2) C)⁻¹ else 0 := by
    intro x
    by_cases hx : x ∈ C
    · rw [if_pos hx]
      exact amplitude_mul_star C ζ hζ hx
    · simp [phaseMemory, phaseAmplitude, hx]
  simp only [h]
  rw [← Finset.sum_filter, Finset.sum_const, card_code, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- Every density matrix is determined by its marginal on all sites. -/
theorem uda_card {M : Op ι} (hM : density M) : UDA (Fintype.card ι) M := by
  refine ⟨hM, fun N _ h => ?_⟩
  have hinj : Set.InjOn (restrictWord (Finset.univ : Finset ι)) (Set.univ : Set (Word ι)) := by
    intro x _ y _ hxy
    funext i
    exact congrFun hxy ⟨i, Finset.mem_univ i⟩
  have hsup : ∀ P : Op ι, codeSupported (Set.univ : Set (Word ι)) P := by
    intro P x y hxy
    simp at hxy
  have hu := h Finset.univ (by simp)
  ext x y
  have hout : outsideEq (Finset.univ : Finset ι) x y :=
    fun i hi => absurd (Finset.mem_univ i) hi
  rw [← marginal_entry_of_injective_restriction Set.univ N (hsup N) Finset.univ hinj x y
      trivial trivial hout,
    ← marginal_entry_of_injective_restriction Set.univ M (hsup M) Finset.univ hinj x y
      trivial trivial hout, hu]

theorem not_uda_below_distance (C : Code ι) (ζ : Word ι → ℂ) (hC : C ≠ ⊥)
    (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) {k : ℕ} (hk : k < minDist C) :
    ¬ UDA k (phaseMemory C ζ) := by
  intro hU
  have hdens : density (diagPart (phaseMemory C ζ)) := by
    refine ⟨psd_diagPart_rankOne _, ?_⟩
    have h := hU.1.2
    simpa [diagPart] using h
  have hagree : marginalAgreement k (phaseMemory C ζ) (diagPart (phaseMemory C ζ)) := by
    intro A hA
    refine marginal_eq_below_distance (C : Set (Word ι)) _ _ ?_ ?_ ?_ (minDist C) ?_ A
      (lt_of_le_of_lt hA hk)
    · rintro x y (h | h)
      · have h' : x ∉ C := h
        simp [phaseMemory, phaseAmplitude, h']
      · have h' : y ∉ C := h
        simp [phaseMemory, phaseAmplitude, h']
    · rintro x y (h | h)
      · have h' : x ∉ C := h
        simp [diagPart, phaseMemory, phaseAmplitude, h']
      · have h' : y ∉ C := h
        simp [diagPart, phaseMemory, phaseAmplitude, h']
    · intro x
      simp [diagPart]
    · intro x hx y hy hxy
      rw [diffSites_eq_supp_sub]
      exact minDist_le (C.sub_mem hx hy) (sub_ne_zero.mpr hxy)
  have heq := hU.2 _ hdens hagree
  obtain ⟨c, hc, hc0, _⟩ := exists_minWord hC
  have hentry : phaseMemory C ζ 0 c = 0 := by
    rw [← heq]
    simp [diagPart, Ne.symm hc0]
  have hne : ∀ x ∈ C, phaseAmplitude C ζ x ≠ 0 := by
    intro x hx h0
    have h := amplitude_mul_star C ζ hζ hx
    rw [h0, zero_mul] at h
    exact inv_ne_zero (pow_ne_zero _ two_ne_zero) h.symm
  exact mul_ne_zero (hne 0 C.zero_mem) (star_ne_zero.mpr (hne c hc)) hentry

/-- **Theorem DS(a).** -/
theorem dsA : claimDSa := by
  intro ι _ _ C ζ hC hζ
  have hmem : UDA (detOrder (phaseMemory C ζ)) (phaseMemory C ζ) :=
    Nat.sInf_mem (s := {k | UDA k (phaseMemory C ζ)})
      ⟨_, uda_card (density_phaseMemory C ζ hζ)⟩
  refine ⟨?_, hmem, fun k hk => not_uda_below_distance C ζ hC hζ hk⟩
  by_contra hlt
  exact not_uda_below_distance C ζ hC hζ (not_le.mp hlt) hmem

end Nightfall.DistanceSaturation
