import Mathlib
import T2UniformParseval
import AllOrderQuantumPath

/-! Theorem 10.1: quantum recovery of a linear task. A complement of the
task space gives task and nuisance frequency groups W and U. The proof
works in actual complex Hilbert spaces and for arbitrary complete
linear measurement amplitudes (in particular square roots of POVM
effects). The circuit path expansion and achievable padded path
construction are linked in separate declarations. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

section Parseval
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sign_sq_eq_one (h₂ : ∀ x : G, x+x=0) (s : AddChar G ℂ) (x : G) :
    (sign s x)^2 = 1 := by
  rw [pow_two, sign_mul h₂, h₂]
  simp [sign]

theorem sign_abs_eq_one (h₂ : ∀ x : G, x+x=0) (s : AddChar G ℂ) (x : G) :
    |sign s x| = 1 := by
  rcases char_sign h₂ s x with h | h <;> simp [sign,h]

/-- Vector-valued Parseval with the exact uniform finite dual normalization. -/
theorem vector_parseval (h₂ : ∀ x : G, x+x=0) (v : G → E) :
    (∑ s : AddChar G ℂ, ‖∑ x, (sign s x : ℂ) • v x‖^2) =
      (Fintype.card G : ℝ) * ∑ x, ‖v x‖^2 := by
  classical
  have hre (r : ℝ) : ((r : ℂ)^2).re = r^2 := by
    simp [pow_two, Complex.mul_re]
  have hnorm (s : AddChar G ℂ) :
      ‖∑ x, (sign s x : ℂ) • v x‖^2 =
        ∑ x, ∑ y, (sign s x * sign s y) * (inner ℂ (v x) (v y)).re := by
    calc
      _ = (inner ℂ (∑ x, (sign s x : ℂ) • v x)
          (∑ x, (sign s x : ℂ) • v x)).re := by
        rw [inner_self_eq_norm_sq_to_K]
        exact (hre _).symm
      _ = _ := by
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
  simp_rw [hnorm]
  calc
    _ = ∑ x : G, ∑ y : G, (∑ s : AddChar G ℂ, sign s x * sign s y) *
        (inner ℂ (v x) (v y)).re := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
    _ = _ := by
      simp_rw [sign_orthog h₂, ite_mul, zero_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · simp only [if_true, inner_self_eq_norm_sq_to_K]
        congr 1
        exact hre _
      · intro y _ hy; simp [Ne.symm hy]
      · simp

/-- Cauchy–Schwarz on a signed sum of any number of Hilbert vectors. -/
theorem signed_sum_energy_bound (h₂ : ∀ x : G, x+x=0)
    (s : AddChar G ℂ) (S : Finset G) (v : G → E) :
    ‖∑ x ∈ S, (sign s x : ℂ) • v x‖^2 ≤
      (S.card : ℝ) * ∑ x ∈ S, ‖v x‖^2 := by
  classical
  have ht : ‖∑ x ∈ S, (sign s x : ℂ) • v x‖ ≤ ∑ x ∈ S, ‖v x‖ := by
    calc
      _ ≤ ∑ x ∈ S, ‖(sign s x : ℂ) • v x‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, sign_abs_eq_one h₂, one_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => ‖v x‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun x _ => norm_nonneg (v x))).mpr ht).trans hcs

end Parseval

section Recovery
variable {W U : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
  [AddCommGroup U] [Fintype U] [DecidableEq U]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

noncomputable def taskSlice (B : Finset (W × U)) (u : U) : Finset W :=
  Finset.univ.filter fun w => (w,u) ∈ B

noncomputable def taskAmplitude (v : W → U → E) (y : AddChar W ℂ)
    (z : AddChar U ℂ) : E :=
  ∑ u, (sign z u : ℂ) • (∑ w, (sign y w : ℂ) • v w u)

theorem task_amplitude_total_energy
    (hW : ∀ w : W, w+w=0) (hU : ∀ u : U, u+u=0) (v : W → U → E) :
    (∑ y : AddChar W ℂ, ∑ z : AddChar U ℂ, ‖taskAmplitude v y z‖^2) =
      (Fintype.card W : ℝ)*(Fintype.card U : ℝ) * ∑ u, ∑ w, ‖v w u‖^2 := by
  classical
  unfold taskAmplitude
  simp_rw [vector_parseval hU]
  rw [← Finset.mul_sum, Finset.sum_comm (f := fun y u => ‖∑ w, (sign y w : ℂ) • v w u‖^2)]
  simp_rw [vector_parseval hW, ← Finset.mul_sum]
  ring

theorem task_coefficients_normalized
    (hW : ∀ w : W, w+w=0) (hU : ∀ u : U, u+u=0) (v : W → U → E)
    (hnorm : ∀ y z, ‖taskAmplitude v y z‖ = 1) :
    (∑ u, ∑ w, ‖v w u‖^2) = 1 := by
  have h := task_amplitude_total_energy hW hU v
  simp only [hnorm, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    mul_one, AddChar.card_eq] at h
  have hpos : 0 < (Fintype.card W : ℝ)*(Fintype.card U : ℝ) := by positivity
  nlinarith

/-- POVM amplitudes M_y are complete exactly when total outcome energy
equals input energy for every state, not only the chosen ensemble. -/
def CompleteMeasurement (M : AddChar W ℂ → E →ₗ[ℂ] F) : Prop :=
  ∀ x : E, (∑ y, ‖M y x‖^2) = ‖x‖^2

noncomputable def averageRecovery (v : W → U → E) (M : AddChar W ℂ → E →ₗ[ℂ] F) : ℝ :=
  (∑ y : AddChar W ℂ, ∑ z : AddChar U ℂ, ‖M y (taskAmplitude v y z)‖^2) /
    ((Fintype.card W : ℝ)*(Fintype.card U : ℝ))

/-- The exact coset-slice upper bound for every normalized
frequency-supported pure-state algorithm and every complete measurement.
The measurement is not restricted to the Fourier measurement. -/
theorem quantum_recovery_upper
    (hW : ∀ w : W, w+w=0) (hU : ∀ u : U, u+u=0)
    (B : Finset (W × U)) (v : W → U → E)
    (hsupp : ∀ w u, (w,u) ∉ B → v w u = 0)
    (hnorm : ∀ y z, ‖taskAmplitude v y z‖ = 1)
    (m : ℕ) (hm : ∀ u, (taskSlice B u).card ≤ m)
    (M : AddChar W ℂ → E →ₗ[ℂ] F) (hM : CompleteMeasurement M) :
    averageRecovery v M ≤ (m : ℝ)/(Fintype.card W : ℝ) := by
  classical
  have he (y : AddChar W ℂ) (u : U) :
      ‖∑ w, (sign y w : ℂ) • M y (v w u)‖^2 ≤
        (m : ℝ)*∑ w, ‖M y (v w u)‖^2 := by
    have hz (w : W) (hw : w ∉ taskSlice B u) : M y (v w u) = 0 := by
      have hn : (w,u) ∉ B := by simpa [taskSlice] using hw
      rw [hsupp w u hn, map_zero]
    have hsum : (∑ w, (sign y w : ℂ) • M y (v w u)) =
        ∑ w ∈ taskSlice B u, (sign y w : ℂ) • M y (v w u) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      rw [hz w hw, smul_zero]
    have hsum2 : (∑ w, ‖M y (v w u)‖^2) =
        ∑ w ∈ taskSlice B u, ‖M y (v w u)‖^2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      rw [hz w hw]; simp
    rw [hsum, hsum2]
    exact (signed_sum_energy_bound hW y (taskSlice B u) (fun w => M y (v w u))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm u)
        (Finset.sum_nonneg fun w _ => sq_nonneg _))
  have hinner (y : AddChar W ℂ) :
      (∑ z : AddChar U ℂ, ‖M y (taskAmplitude v y z)‖^2) =
        (Fintype.card U : ℝ)*∑ u, ‖∑ w, (sign y w : ℂ) • M y (v w u)‖^2 := by
    simp only [taskAmplitude, map_sum, map_smul]
    exact vector_parseval hU _
  have htotal :
      (∑ y : AddChar W ℂ, ∑ z : AddChar U ℂ, ‖M y (taskAmplitude v y z)‖^2) ≤
        (Fintype.card U : ℝ) * (m : ℝ) := by
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ y : AddChar W ℂ, ∑ u : U, (m : ℝ)*∑ w, ‖M y (v w u)‖^2 :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun u _ => he y u
      _ = (m : ℝ) * ∑ u, ∑ w, ‖v w u‖^2 := by
        simp only [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => hM (v w u)
      _ = _ := by rw [task_coefficients_normalized hW hU v hnorm, mul_one]
  unfold averageRecovery
  have hWpos : 0 < (Fintype.card W : ℝ) := by positivity
  have hUpos : 0 < (Fintype.card U : ℝ) := by positivity
  apply (div_le_iff₀ (mul_pos hWpos hUpos)).2
  calc
    _ ≤ (Fintype.card U : ℝ)*(m : ℝ) := htotal
    _ = (m : ℝ)/(Fintype.card W : ℝ) *
        ((Fintype.card W : ℝ)*(Fintype.card U : ℝ)) := by
      field_simp [hWpos.ne'] <;> ring

end Recovery

section Circuit
open Nightfall.AllOrder.Quantum
variable {A : Type*} [Fintype A] [DecidableEq A]
variable {W U : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
  [AddCommGroup U] [Fintype U] [DecidableEq U]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pathFrequency (label : A → W × U) {t : ℕ} (b : Fin t → A) : W × U :=
  ∑ j, label (b j)

def queryBall (label : A → W × U) (t : ℕ) : Finset (W × U) :=
  Finset.univ.image (pathFrequency label (t := t))

noncomputable def queryCoefficient (label : A → W × U)
    (P : A → E →ₗ[ℂ] E) (Ugate : ℕ → E →ₗ[ℂ] E) (ψ : E) (t : ℕ) (w : W) (u : U) : E :=
  ∑ b ∈ Finset.univ.filter (fun b : Fin t → A => pathFrequency label b = (w,u)),
    path P Ugate ψ t b

theorem query_coefficient_support (label : A → W × U)
    (P : A → E →ₗ[ℂ] E) (Ugate : ℕ → E →ₗ[ℂ] E) (ψ : E) (t : ℕ) :
    ∀ w u, (w,u) ∉ queryBall label t → queryCoefficient label P Ugate ψ t w u = 0 := by
  classical
  intro w u h
  have he : (Finset.univ.filter fun b : Fin t → A => pathFrequency label b = (w,u)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact h (Finset.mem_image.mpr ⟨b, mem_univ _, (Finset.mem_filter.mp hb).2⟩)
  simp [queryCoefficient, he]

theorem sign_finite_sum {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]
    (h₂ : ∀ x : G, x+x=0) (s : AddChar G ℂ) (f : J → G) (S : Finset J) :
    sign s (∑ j ∈ S, f j) = ∏ j ∈ S, sign s (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | @insert a S ha ih => rw [sum_insert ha, prod_insert ha, ← Nightfall.StructuralInformation.T2UniformParseval.sign_mul h₂, ih]

/-- The actual t-query phase-oracle run has precisely the frequency
support used in quantum_recovery_upper. Query phases are characters of
the task and nuisance labels, and the interleaving gates are linear. -/
theorem query_frequency_expansion
    (hW : ∀ w : W, w+w=0) (hU : ∀ u : U, u+u=0)
    (label : A → W × U) (P : A → E →ₗ[ℂ] E) (Ugate : ℕ → E →ₗ[ℂ] E)
    (ψ : E) (t : ℕ) (y : AddChar W ℂ) (z : AddChar U ℂ) :
    run P Ugate ψ t (fun _ a => sign y (label a).1 * sign z (label a).2) =
      taskAmplitude (queryCoefficient label P Ugate ψ t) y z := by
  classical
  rw [run_path_expansion]
  have hfactor (b : Fin t → A) :
      (∏ j, sign y (label (b j)).1 * sign z (label (b j)).2) =
        sign y (pathFrequency label b).1 * sign z (pathFrequency label b).2 := by
    rw [Finset.prod_mul_distrib, ← sign_finite_sum hW y, ← sign_finite_sum hU z]
    unfold pathFrequency
    congr 1 <;> simp [Prod.fst_sum, Prod.snd_sum]
  simp_rw [hfactor]
  unfold taskAmplitude queryCoefficient
  simp only [Finset.smul_sum, smul_smul, ← Complex.ofReal_mul, mul_comm (sign z _)]
  rw [← Fintype.sum_prod_type (f := fun p : U × W =>
    ∑ b ∈ Finset.univ.filter (fun b : Fin t → A => pathFrequency label b = (p.2,p.1)),
      ((sign y p.2 * sign z p.1 : ℝ) : ℂ) • path P Ugate ψ t b)]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin t → A))
    (fun b => (pathFrequency label b).swap)]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr
  · ext b; simp [Prod.ext_iff, and_comm]
  · intro b hb
    have he := (Finset.mem_filter.mp hb).2
    simp [he]

/-- Explicit padded-path phase realization for each frequency in a
chosen slice. The path table is a free coherent computation; it depends
on the label and the target basis state, never on the hidden secret. -/
theorem padded_path_phase
    (hW : ∀ w : W, w+w=0) (hU : ∀ u : U, u+u=0)
    (label : A → W × U) (t : ℕ) (y : AddChar W ℂ) (z : AddChar U ℂ)
    (w : W) (u : U) (b : Fin t → A) (hb : pathFrequency label b = (w,u)) :
    (∏ j, sign y (label (b j)).1 * sign z (label (b j)).2) =
      sign y w * sign z u := by
  rw [Finset.prod_mul_distrib, ← sign_finite_sum hW y, ← sign_finite_sum hU z]
  have h₁ := congrArg Prod.fst hb
  have h₂ := congrArg Prod.snd hb
  unfold pathFrequency at h₁ h₂
  simp only [Prod.fst_sum, Prod.snd_sum] at h₁ h₂
  rw [h₁, h₂]

/-- Every nonempty slice element has an actual t-query path, by the
definition of the ball as the image of all padded words. -/
theorem query_ball_has_paths (label : A → W × U) (t : ℕ) (u : U)
    (S : Finset W) (hs : ∀ w ∈ S, (w,u) ∈ queryBall label t) :
    ∃ b : {w // w ∈ S} → Fin t → A,
      ∀ w, pathFrequency label (b w) = (w.val,u) := by
  classical
  have h (w : {w // w ∈ S}) : ∃ b : Fin t → A, pathFrequency label b = (w.val,u) := by
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hs w.val w.property)
    exact ⟨b,hb⟩
  choose b hb using h
  exact ⟨b,hb⟩

end Circuit
end Nightfall.GEv6
