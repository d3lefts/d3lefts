import GSHamiltonianStatements
import GSConstant
import DSForm

/-! Positive forms, effects and trace distance on the matrix model. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Generic
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem form_add_op (M N : Op κ) (u v : Word κ → ℂ) :
    form (M + N) u v = form M u v + form N u v := by
  simp only [form, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem form_sub_op (M N : Op κ) (u v : Word κ → ℂ) :
    form (M - N) u v = form M u v - form N u v := by
  simp only [form, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem form_smul_op (c : ℂ) (M : Op κ) (u v : Word κ → ℂ) :
    form (c • M) u v = c * form M u v := by
  simp only [form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

theorem form_sum_op {α : Type*} (s : Finset α) (M : α → Op κ) (u v : Word κ → ℂ) :
    form (∑ a ∈ s, M a) u v = ∑ a ∈ s, form (M a) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add_op, ih]

theorem form_one (u v : Word κ → ℂ) : form (1 : Op κ) u v = ∑ x, star (u x) * v x := by
  unfold form
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [Matrix.one_apply_eq, mul_one]
  · intro y _ hy
    rw [Matrix.one_apply_ne (Ne.symm hy), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem star_real (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

theorem star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem form_one_re (u : Word κ → ℂ) :
    (form (1 : Op κ) u u).re = ∑ x, Complex.normSq (u x) := by
  rw [form_one, Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ => star_mul_self_re _

theorem psd_iff {M : Op κ} : psd M ↔ (∀ x y, M x y = star (M y x)) ∧
    ∀ v : Word κ → ℂ, 0 ≤ (form M v v).re := Iff.rfl

theorem psd_add {M N : Op κ} (hM : psd M) (hN : psd N) : psd (M + N) := by
  refine psd_iff.mpr ⟨fun x y => ?_, fun v => ?_⟩
  · rw [Matrix.add_apply, Matrix.add_apply, star_add, ← hM.1 x y, ← hN.1 x y]
  · rw [form_add_op, Complex.add_re]
    exact add_nonneg (hM.2 v) (hN.2 v)

theorem psd_zero : psd (0 : Op κ) := by
  refine psd_iff.mpr ⟨fun x y => by simp, fun v => by simp [form]⟩

theorem psd_sum {α : Type*} (s : Finset α) (M : α → Op κ) (h : ∀ a ∈ s, psd (M a)) :
    psd (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact psd_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact psd_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem psd_smul {M : Op κ} (hM : psd M) {c : ℝ} (hc : 0 ≤ c) : psd ((c : ℂ) • M) := by
  refine psd_iff.mpr ⟨fun x y => ?_, fun v => ?_⟩
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul',
      ← hM.1 x y, Complex.star_def, Complex.conj_ofReal]
  · rw [form_smul_op, Complex.re_ofReal_mul]
    exact mul_nonneg hc (hM.2 v)

theorem psd_pure (a : Word κ → ℂ) : psd (pureOp a) := psd_rankOne a

/-- Spectral decomposition, entrywise. -/
theorem spectral_entries {M : Op κ} (h : M.IsHermitian) (x y : Word κ) :
    M x y = ∑ k, (h.eigenvalues k : ℂ) *
      ((h.eigenvectorBasis k) x * star ((h.eigenvectorBasis k) y)) := by
  have h1 := congrFun (congrFun h.spectral_theorem x) y
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.IsHermitian.eigenvectorUnitary_apply]
  show _ * ((h.eigenvalues k : ℝ) : ℂ) * star ((h.eigenvectorBasis k) y) = _
  ring

theorem eigen_orthonormal {M : Op κ} (h : M.IsHermitian) (k l : Word κ) :
    ∑ x, star ((h.eigenvectorBasis k) x) * (h.eigenvectorBasis l) x =
      if k = l then 1 else 0 := by
  have h1 := (orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal) k l
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  rw [← h1]
  unfold dotProduct
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- A positive matrix is a sum of rank-one matrices. -/
theorem psd_decomp {M : Op κ} (hM : psd M) :
    ∃ w : Word κ → Word κ → ℂ, ∀ x y, M x y = ∑ k, w k x * star (w k y) := by
  have h : M.IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    exact (hM.1 x y).symm
  have hnn : ∀ k, 0 ≤ h.eigenvalues k := by
    intro k
    have h1 : form M (fun x => (h.eigenvectorBasis k) x) (fun x => (h.eigenvectorBasis k) x) =
        (h.eigenvalues k : ℂ) := by
      have h2 := congrFun (h.mulVec_eigenvectorBasis k)
      unfold form
      have h3 : ∀ x, ∑ y, star ((h.eigenvectorBasis k) x) * M x y *
          (h.eigenvectorBasis k) y =
          (h.eigenvalues k : ℂ) * (star ((h.eigenvectorBasis k) x) *
            (h.eigenvectorBasis k) x) := by
        intro x
        have h4 : ∑ y, M x y * (h.eigenvectorBasis k) y =
            (h.eigenvalues k : ℂ) * (h.eigenvectorBasis k) x := by
          have h5 := h2 x
          simp only [Pi.smul_apply, Complex.real_smul] at h5
          exact h5
        simp only [mul_assoc]
        rw [← Finset.mul_sum, h4]
        ring
      simp only [h3]
      rw [← Finset.mul_sum, eigen_orthonormal h k k, if_pos rfl, mul_one]
    have h2 := (psd_iff.mp hM).2 (fun x => (h.eigenvectorBasis k) x)
    rw [h1, Complex.ofReal_re] at h2
    exact h2
  refine ⟨fun k x => ((Real.sqrt (h.eigenvalues k) : ℝ) : ℂ) * (h.eigenvectorBasis k) x,
    fun x y => ?_⟩
  rw [spectral_entries h x y]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ((Real.sqrt (h.eigenvalues k) : ℝ) : ℂ) * ((Real.sqrt (h.eigenvalues k) : ℝ) : ℂ) =
      (h.eigenvalues k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn k)]
  simp only [star_mul', star_real]
  rw [← h1]
  ring

theorem expect_decomp (M : Op κ) {N : Op κ} {α : Type*} [Fintype α] {w : α → Word κ → ℂ}
    (h : ∀ x y, N x y = ∑ k, w k x * star (w k y)) :
    expect M N = ∑ k, form M (w k) (w k) := by
  unfold expect form
  simp only [h, Finset.mul_sum]
  have h1 : ∀ x, ∑ y, ∑ k, M x y * (w k y * star (w k x)) =
      ∑ k, ∑ y, star (w k x) * M x y * w k y := by
    intro x
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [h1]
  exact Finset.sum_comm

theorem expect_pure (M : Op κ) (a : Word κ → ℂ) : expect M (pureOp a) = form M a a := by
  unfold expect form pureOp
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem expect_comm (M N : Op κ) : expect M N = expect N M := by
  unfold expect
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

theorem expect_add (M M' N : Op κ) : expect (M + M') N = expect M N + expect M' N := by
  simp only [expect, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem expect_sub (M M' N : Op κ) : expect (M - M') N = expect M N - expect M' N := by
  simp only [expect, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem expect_sub_right (M N N' : Op κ) : expect M (N - N') = expect M N - expect M N' := by
  simp only [expect, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem expect_smul (c : ℂ) (M N : Op κ) : expect (c • M) N = c * expect M N := by
  simp only [expect, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem expect_sum {α : Type*} (s : Finset α) (M : α → Op κ) (N : Op κ) :
    expect (∑ a ∈ s, M a) N = ∑ a ∈ s, expect (M a) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expect]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, expect_add, ih]

theorem expect_one (N : Op κ) : expect 1 N = ∑ x, N x x := by
  unfold expect
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [Matrix.one_apply_eq, one_mul]
  · intro y _ hy
    rw [Matrix.one_apply_ne (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem expect_nonneg {M N : Op κ} (hM : psd M) (hN : psd N) : 0 ≤ (expect M N).re := by
  obtain ⟨w, hw⟩ := psd_decomp hN
  rw [expect_decomp M hw, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ => hM.2 (w k)

/-! ### Trace distance -/

theorem effect_zero : Effect (0 : Op κ) := by
  refine ⟨psd_zero, ?_⟩
  rw [sub_zero]
  refine psd_iff.mpr ⟨fun x y => ?_, fun v => ?_⟩
  · by_cases h : x = y
    · rw [h, Matrix.one_apply_eq, star_one]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), star_zero]
  · rw [form_one_re]
    exact Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _

theorem effect_expect_le {E N : Op κ} (hE : Effect E) (hN : density N) :
    0 ≤ (expect E N).re ∧ (expect E N).re ≤ 1 := by
  refine ⟨expect_nonneg hE.1 hN.1, ?_⟩
  have h := expect_nonneg hE.2 hN.1
  rw [expect_sub, expect_one, hN.2, Complex.sub_re, Complex.one_re] at h
  linarith

theorem bdd_traceDist {M N : Op κ} (hM : density M) (hN : density N) :
    BddAbove {t | ∃ E : Op κ, Effect E ∧ t = (expect E (M - N)).re} := by
  refine ⟨1, ?_⟩
  rintro t ⟨E, hE, rfl⟩
  rw [expect_sub_right, Complex.sub_re]
  linarith [(effect_expect_le hE hM).2, (effect_expect_le hE hN).1]

theorem le_traceDist {M N : Op κ} (hM : density M) (hN : density N) {E : Op κ}
    (hE : Effect E) : (expect E (M - N)).re ≤ traceDist M N :=
  le_csSup (bdd_traceDist hM hN) ⟨E, hE, rfl⟩

theorem traceDist_le {M N : Op κ} {t : ℝ}
    (h : ∀ E : Op κ, Effect E → (expect E (M - N)).re ≤ t) : traceDist M N ≤ t := by
  refine csSup_le ⟨_, 0, effect_zero, rfl⟩ ?_
  rintro s ⟨E, hE, rfl⟩
  exact h E hE

theorem traceDist_nonneg {M N : Op κ} (hM : density M) (hN : density N) :
    0 ≤ traceDist M N := by
  have h := le_traceDist hM hN effect_zero
  have h0 : expect (0 : Op κ) (M - N) = 0 := by simp [expect]
  rwa [h0, Complex.zero_re] at h

theorem traceDist_self {M : Op κ} (hM : density M) : traceDist M M = 0 := by
  refine le_antisymm (traceDist_le fun E _ => ?_) (traceDist_nonneg hM hM)
  rw [sub_self]
  simp [expect]

end Generic

section Lift
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem outsideEq_symm {A : Finset ι} {x y : Word ι} (h : outsideEq A x y) :
    outsideEq A y x := fun i hi => (h i hi).symm

theorem lift_pos {A : Finset ι} (E : Op A) {x y : Word ι} (h : outsideEq A x y) :
    lift A E x y = E (restrictWord A x) (restrictWord A y) := by
  unfold lift
  exact if_pos h

theorem lift_neg {A : Finset ι} (E : Op A) {x y : Word ι} (h : ¬ outsideEq A x y) :
    lift A E x y = 0 := by
  unfold lift
  exact if_neg h

theorem eq_of_restrict {A : Finset ι} {x y : Word ι} (h : outsideEq A x y)
    (h' : restrictWord A x = restrictWord A y) : x = y := by
  funext i
  by_cases hi : i ∈ A
  · exact congrFun h' ⟨i, hi⟩
  · exact h i hi

theorem lift_one (A : Finset ι) : lift A (1 : Op A) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [lift_pos _ (fun _ _ => rfl), Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hxy]
    by_cases h : outsideEq A x y
    · rw [lift_pos _ h, Matrix.one_apply_ne fun h' => hxy (eq_of_restrict h h')]
    · exact lift_neg _ h

theorem lift_sub (A : Finset ι) (E F : Op A) : lift A (E - F) = lift A E - lift A F := by
  ext x y
  rw [Matrix.sub_apply]
  by_cases h : outsideEq A x y
  · rw [lift_pos _ h, lift_pos _ h, lift_pos _ h, Matrix.sub_apply]
  · rw [lift_neg _ h, lift_neg _ h, lift_neg _ h, sub_zero]

theorem lift_smul (A : Finset ι) (c : ℂ) (E : Op A) : lift A (c • E) = c • lift A E := by
  ext x y
  rw [Matrix.smul_apply]
  by_cases h : outsideEq A x y
  · rw [lift_pos _ h, lift_pos _ h, Matrix.smul_apply]
  · rw [lift_neg _ h, lift_neg _ h, smul_zero]

theorem lift_rePart (A : Finset ι) (U : Op A) : lift A (rePart U) = rePart (lift A U) := by
  ext x y
  by_cases h : outsideEq A x y
  · simp only [rePart, lift_pos _ h, lift_pos _ (outsideEq_symm h)]
  · have h' : ¬ outsideEq A y x := fun h'' => h (outsideEq_symm h'')
    simp only [rePart, lift_neg _ h, lift_neg _ h', star_zero, add_zero, zero_div]

/-- The expectation of a local operator is read off the marginal. -/
theorem expect_lift (A : Finset ι) (E : Op A) (N : Op ι) :
    expect (lift A E) N = expect E (marginal A N) := by
  classical
  have h1 : ∀ p q : Word A, E p q * marginal A N q p = ∑ y : Word ι, ∑ x : Word ι,
      (if restrictWord A y = q ∧ restrictWord A x = p ∧ outsideEq A y x
        then E p q * N y x else 0) := by
    intro p q
    unfold marginal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : restrictWord A y = q ∧ restrictWord A x = p ∧ outsideEq A y x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  have h2 : ∀ p : Word A, ∑ q : Word A, E p q * marginal A N q p =
      ∑ y : Word ι, ∑ x : Word ι, (if restrictWord A x = p ∧ outsideEq A y x
        then E p (restrictWord A y) * N y x else 0) := by
    intro p
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (restrictWord A y)]
    · by_cases h : restrictWord A x = p ∧ outsideEq A y x
      · rw [if_pos h, if_pos ⟨rfl, h⟩]
      · rw [if_neg h, if_neg fun h' => h h'.2]
    · intro q _ hq
      exact if_neg fun h => hq h.1.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold expect
  simp only [h2]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word A)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word A)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (restrictWord A x)]
  · by_cases h : outsideEq A y x
    · rw [if_pos ⟨rfl, h⟩, lift_pos _ (outsideEq_symm h)]
    · rw [if_neg fun h' => h h'.2, lift_neg _ fun h' => h (outsideEq_symm h'), zero_mul]
  · intro p _ hp
    exact if_neg fun h => hp h.1.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The word with the sites of `A` erased. -/
def cutOff (A : Finset ι) (x : Word ι) : Word ι := fun i => if i ∈ A then 0 else x i

theorem psd_lift {A : Finset ι} {E : Op A} (hE : psd E) : psd (lift A E) := by
  classical
  obtain ⟨w, hw⟩ := psd_decomp hE
  have hcut : ∀ x y : Word ι, outsideEq A x y ↔ cutOff A x = cutOff A y := by
    intro x y
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ A
      · simp [cutOff, hi]
      · simp [cutOff, hi, h i hi]
    · intro h i hi
      have h1 := congrFun h i
      simpa [cutOff, hi] using h1
  let W : Word A → Word ι → Word ι → ℂ := fun k b x =>
    if cutOff A x = b then w k (restrictWord A x) else 0
  have hsum : lift A E = ∑ k, ∑ b, pureOp (W k b) := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [Matrix.sum_apply]
    by_cases h : outsideEq A x y
    · rw [lift_pos _ h, hw]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (cutOff A x)]
      · simp only [pureOp, W, if_true, if_pos ((hcut x y).mp h).symm]
      · intro b _ hb
        simp only [pureOp, W, if_neg (Ne.symm hb), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [lift_neg _ h]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : cutOff A x = b
      · have h2 : cutOff A y ≠ b := fun h2 => h ((hcut x y).mpr (h1.trans h2.symm))
        simp only [pureOp, W, if_neg h2, star_zero, mul_zero]
      · simp only [pureOp, W, if_neg h1, zero_mul]
  rw [hsum]
  exact psd_sum _ _ fun k _ => psd_sum _ _ fun b _ => psd_pure _

theorem effect_lift {A : Finset ι} {E : Op A} (hE : Effect E) : Effect (lift A E) := by
  refine ⟨psd_lift hE.1, ?_⟩
  rw [← lift_one A, ← lift_sub]
  exact psd_lift hE.2

theorem density_marginal {N : Op ι} (hN : density N) (A : Finset ι) :
    density (marginal A N) := by
  classical
  refine ⟨psd_iff.mpr ⟨fun p q => ?_, fun v => ?_⟩, ?_⟩
  · unfold marginal
    rw [star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : restrictWord A x = p ∧ restrictWord A y = q ∧ outsideEq A x y
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, outsideEq_symm h.2.2⟩]
      exact hN.1.1 x y
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2.1, h'.1, outsideEq_symm h'.2.2⟩, star_zero]
  · rw [← expect_pure, expect_comm, ← expect_lift]
    exact expect_nonneg (psd_lift (psd_pure v)) hN.1
  · have h := shiftTrace_marginal A (0 : Word ι) (fun _ _ => rfl) N
    have h0 : restrictWord A (0 : Word ι) = 0 := rfl
    simp only [h0, add_zero] at h
    rw [h]
    exact hN.2

theorem marginal_sub (A : Finset ι) (M N : Op ι) :
    marginal A (M - N) = marginal A M - marginal A N := by
  classical
  ext p q
  rw [Matrix.sub_apply]
  unfold marginal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : restrictWord A x = p ∧ restrictWord A y = q ∧ outsideEq A x y
  · rw [if_pos h, if_pos h, if_pos h, Matrix.sub_apply]
  · rw [if_neg h, if_neg h, if_neg h, sub_zero]

theorem traceDist_marginal_le {M N : Op ι} (hM : density M) (hN : density N)
    (A : Finset ι) : traceDist (marginal A M) (marginal A N) ≤ traceDist M N := by
  refine traceDist_le fun E hE => ?_
  rw [← marginal_sub, ← expect_lift]
  exact le_traceDist hM hN (effect_lift hE)

theorem bdd_localDist {M N : Op ι} (hM : density M) (hN : density N) (k : ℕ) :
    BddAbove {t | ∃ A : Finset ι, A.card ≤ k ∧
      t = traceDist (marginal A M) (marginal A N)} := by
  refine ⟨traceDist M N, ?_⟩
  rintro t ⟨A, _, rfl⟩
  exact traceDist_marginal_le hM hN A

theorem le_localDist {M N : Op ι} (hM : density M) (hN : density N) {k : ℕ}
    {A : Finset ι} (hA : A.card ≤ k) :
    traceDist (marginal A M) (marginal A N) ≤ localDist k M N :=
  le_csSup (bdd_localDist hM hN k) ⟨A, hA, rfl⟩

theorem localDist_le {M N : Op ι} (hM : density M) (hN : density N) (k : ℕ) :
    localDist k M N ≤ traceDist M N := by
  refine csSup_le ⟨_, ∅, by simp, rfl⟩ ?_
  rintro t ⟨A, _, rfl⟩
  exact traceDist_marginal_le hM hN A

theorem localDist_zero {M N : Op ι} (hN : density N) {k : ℕ}
    (h : marginalAgreement k M N) : localDist k M N = 0 := by
  have hset : {t | ∃ A : Finset ι, A.card ≤ k ∧
      t = traceDist (marginal A M) (marginal A N)} = {0} := by
    ext t
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [h A hA]
      exact traceDist_self (density_marginal hN A)
    · rintro rfl
      refine ⟨∅, by simp, ?_⟩
      rw [h ∅ (by simp)]
      exact (traceDist_self (density_marginal hN ∅)).symm
  unfold localDist
  rw [hset, csSup_singleton]

end Lift

end Nightfall.GeometryOfStatistics
