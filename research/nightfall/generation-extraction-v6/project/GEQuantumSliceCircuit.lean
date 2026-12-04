import GEQuantumAttainment

/-! §10.1: the actual compute-query-uncompute realization.
The free reversible gate is a controlled swap of the query register
between its fixed initial address and the selected path label.
The oracle is the diagonal sign operator on the address register.
After each paid query the address is uncomputed, exactly. -/
namespace Nightfall.GEv6.SliceCircuit
open Finset
open Nightfall.StructuralInformation.T2UniformParseval
open Nightfall.GEv6
section
variable {W U A : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
  [AddCommGroup U] [Fintype U] [DecidableEq U]
  [Fintype A] [DecidableEq A]

abbrev Register (W A : Type*) := W → A → ℂ

noncomputable def embed (c : W → ℂ) (b : W → A) : Register W A :=
  fun w a => if a=b w then c w else 0

noncomputable def lookupGate (a0 : A) (b : W → A) (v : Register W A) : Register W A :=
  fun w a => v w (Equiv.swap a0 (b w) a)

noncomputable def phaseGate (label : A → W × U)
    (y : AddChar W ℂ) (z : AddChar U ℂ) (v : Register W A) : Register W A :=
  fun w a => (sign y (label a).1 * sign z (label a).2 : ℝ) • v w a

noncomputable def circuitStep (label : A → W × U)
    (y : AddChar W ℂ) (z : AddChar U ℂ) (a0 : A) (b : W → A)
    (v : Register W A) : Register W A :=
  lookupGate a0 b (phaseGate label y z (lookupGate a0 b v))

noncomputable def energy (v : Register W A) : ℝ :=
  ∑ w, ∑ a, ‖v w a‖^2

theorem lookup_involution (a0 : A) (b : W → A) (v : Register W A) :
    lookupGate a0 b (lookupGate a0 b v) = v := by
  funext w a
  simp [lookupGate,Equiv.swap_apply_self,Equiv.swap_apply_def]

theorem lookup_preserves_energy (a0 : A) (b : W → A) (v : Register W A) :
    energy (lookupGate a0 b v) = energy v := by
  unfold energy
  apply Finset.sum_congr rfl
  intro w _
  change (∑ a, ‖v w (Equiv.swap a0 (b w) a)‖^2) = ∑ a, ‖v w a‖^2
  exact Equiv.sum_comp (Equiv.swap a0 (b w)) (fun a => ‖v w a‖^2)

theorem phase_preserves_energy
    (hW : ∀ w : W,w+w=0) (hU : ∀ u : U,u+u=0)
    (label : A → W × U) (y : AddChar W ℂ) (z : AddChar U ℂ)
    (v : Register W A) :
    energy (phaseGate label y z v) = energy v := by
  unfold energy
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro a _
  simp [phaseGate,norm_smul,Real.norm_eq_abs,abs_mul,sign_abs_eq_one hW,
    sign_abs_eq_one hU]

theorem lookup_embed (a0 : A) (b : W → A) (c : W → ℂ) :
    lookupGate a0 b (embed c (fun _ => a0)) = embed c b := by
  funext w a
  unfold lookupGate embed
  by_cases h : a=b w
  · subst a
    simp
  · have hn : Equiv.swap a0 (b w) a ≠ a0 := by
      intro he
      apply h
      apply (Equiv.swap a0 (b w)).injective
      simpa using he
    simp [h,hn]

theorem lookup_uncompute (a0 : A) (b : W → A) (c : W → ℂ) :
    lookupGate a0 b (embed c b) = embed c (fun _ => a0) := by
  rw [← lookup_embed a0 b c, lookup_involution]

theorem phase_embed (label : A → W × U) (y : AddChar W ℂ) (z : AddChar U ℂ)
    (b : W → A) (c : W → ℂ) :
    phaseGate label y z (embed c b) =
      embed (fun w => (sign y (label (b w)).1 * sign z (label (b w)).2 : ℝ) • c w) b := by
  funext w a
  by_cases h : a=b w
  · subst a
    simp [phaseGate,embed]
  · simp [phaseGate,embed,h]

theorem step_compute_uncompute (label : A → W × U)
    (y : AddChar W ℂ) (z : AddChar U ℂ) (a0 : A) (b : W → A) (c : W → ℂ) :
    circuitStep label y z a0 b (embed c (fun _ => a0)) =
      embed (fun w => (sign y (label (b w)).1 * sign z (label (b w)).2 : ℝ) • c w)
        (fun _ => a0) := by
  rw [circuitStep,lookup_embed,phase_embed,lookup_uncompute]

noncomputable def paddedCircuit (label : A → W × U)
    (y : AddChar W ℂ) (z : AddChar U ℂ) (a0 : A) (c : W → ℂ) :
    (t : ℕ) → (W → Fin t → A) → Register W A
  | 0,_ => embed c (fun _ => a0)
  | t+1,b => circuitStep label y z a0 (fun w => b w 0)
      (paddedCircuit label y z a0 c t (fun w j => b w j.succ))

theorem padded_circuit_output (label : A → W × U)
    (y : AddChar W ℂ) (z : AddChar U ℂ) (a0 : A) (c : W → ℂ) :
    ∀ (t : ℕ) (b : W → Fin t → A),
      paddedCircuit label y z a0 c t b =
        embed (fun w => (∏ j, sign y (label (b w j)).1 * sign z (label (b w j)).2 : ℝ) • c w)
          (fun _ => a0) := by
  intro t
  induction t with
  | zero =>
    intro b
    simp [paddedCircuit]
  | succ t ih =>
    intro b
    rw [paddedCircuit,ih,step_compute_uncompute]
    congr 1
    funext w
    rw [Fin.prod_univ_succ, mul_smul]

theorem embed_energy (c : W → ℂ) (b : W → A) :
    energy (embed c b) = ∑ w, ‖c w‖^2 := by
  classical
  unfold energy
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (b w)]
  · simp [embed]
  · intro a _ ha
    simp [embed,ha]
  · simp

noncomputable def uniformSlice (S : Finset W) (w : W) : ℂ :=
  if w ∈ S then 1 / (Real.sqrt (S.card : ℝ) : ℂ) else 0

theorem slice_input_normalized (S : Finset W) (hS : S.Nonempty) (a0 : A) :
    energy (embed (uniformSlice S) (fun _ => a0)) = 1 := by
  rw [embed_energy]
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have he (w : W) : ‖uniformSlice S w‖^2 = if w ∈ S then 1/(S.card : ℝ) else 0 := by
    by_cases h : w ∈ S
    · simp [uniformSlice,h,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt hm.le]
    · simp [uniformSlice,h]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp [hm.ne']

theorem actual_slice_circuit_state
    (hW : ∀ w : W,w+w=0) (hU : ∀ u : U,u+u=0)
    (label : A → W × U) (S : Finset W) (u : U)
    (a0 : A) (t : ℕ) (b : W → Fin t → A)
    (hb : ∀ w ∈ S,pathFrequency label (b w) = (w,u))
    (y : AddChar W ℂ) (z : AddChar U ℂ) :
    paddedCircuit label y z a0 (uniformSlice S) t b =
      embed (fun w => (sign z u : ℂ) * sliceState S y w) (fun _ => a0) := by
  rw [padded_circuit_output]
  congr 1
  funext w
  by_cases hw : w ∈ S
  · rw [padded_path_phase hW hU label t y z w u (b w) (hb w hw)]
    simp only [uniformSlice,sliceState,if_pos hw,Complex.real_smul,Complex.ofReal_mul]
    ring
  · simp [uniformSlice,sliceState,hw]

theorem actual_slice_fourier_probability
    (hW : ∀ w : W,w+w=0) (hU : ∀ u : U,u+u=0)
    (label : A → W × U) (S : Finset W) (hS : S.Nonempty) (u : U)
    (a0 : A) (t : ℕ) (b : W → Fin t → A)
    (hb : ∀ w ∈ S,pathFrequency label (b w) = (w,u))
    (y : AddChar W ℂ) (z : AddChar U ℂ) :
    ‖fourierOutcome (fun w => paddedCircuit label y z a0 (uniformSlice S) t b w a0) y‖^2 =
      (S.card : ℝ)/(Fintype.card W : ℝ) := by
  rw [actual_slice_circuit_state hW hU label S u a0 t b hb y z]
  have he : (fun w => embed (fun w => (sign z u : ℂ)*sliceState S y w)
      (fun _ => a0) w a0) = fun w => (sign z u : ℂ)*sliceState S y w := by
    funext w
    simp [embed]
  rw [he]
  have hf : fourierOutcome (fun w => (sign z u : ℂ)*sliceState S y w) y =
      (sign z u : ℂ)*fourierOutcome (sliceState S y) y := by
    unfold fourierOutcome
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hf,norm_mul,Complex.norm_real,Real.norm_eq_abs,sign_abs_eq_one hU,one_mul]
  exact slice_fourier_correct_probability hW S hS y

theorem actual_slice_paths_attain
    (hW : ∀ w : W,w+w=0) (hU : ∀ u : U,u+u=0)
    (label : A → W × U) (S : Finset W) (hS : S.Nonempty) (u : U)
    (a0 : A) (t : ℕ) (hs : ∀ w ∈ S,(w,u) ∈ queryBall label t) :
    ∃ b : W → Fin t → A, ∀ y : AddChar W ℂ, ∀ z : AddChar U ℂ,
      ‖fourierOutcome (fun w => paddedCircuit label y z a0 (uniformSlice S) t b w a0) y‖^2 =
        (S.card : ℝ)/(Fintype.card W : ℝ) := by
  classical
  obtain ⟨f,hf⟩ := query_ball_has_paths label t u S hs
  let b : W → Fin t → A := fun w => if h : w ∈ S then f ⟨w,h⟩ else fun _ => a0
  have hb : ∀ w ∈ S,pathFrequency label (b w) = (w,u) := by
    intro w hw
    simp [b,hw,hf]
  exact ⟨b,fun y z => actual_slice_fourier_probability hW hU label S hS u a0 t b hb y z⟩

end
end Nightfall.GEv6.SliceCircuit
