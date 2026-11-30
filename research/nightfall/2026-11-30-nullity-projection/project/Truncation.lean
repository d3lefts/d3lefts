import ProjectionBound

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Existence of an actual original-coordinate top-Q set, including ties. -/
theorem exists_top_set (v : I → ℝ) (Q : ℕ) (hq : Q ≤ Fintype.card I) :
    ∃ J : Finset I, J.card=Q ∧ ∀ i ∈ J, ∀ k ∉ J, v k ≤ v i := by
  classical
  induction Q with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ Q ih =>
    obtain ⟨J,hJ,hord⟩ := ih (by omega)
    have hne : (univ \ J).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff (Finset.subset_univ J),Finset.card_univ,hJ]
      omega
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (univ \ J) v hne
    have hin : i ∉ J := (Finset.mem_sdiff.mp hi).2
    refine ⟨insert i J,by simp [hin,hJ],?_⟩
    intro k hk l hl
    have hlj : l ∉ J := fun hj => hl (Finset.mem_insert_of_mem hj)
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hmax l (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hlj⟩)
    · exact hord k hk l hlj

/-- Exact scalar top-coordinate lemma 5.2, with no sorting premise on
the input: the ordering is supplied by exists_top_set. -/
theorem top_tail (v : I → ℝ) (J : Finset I) (Q : ℕ) (Γ : ℝ)
    (hQ : 0 < Q) (hcard : J.card=Q) (hsmall : Q < Fintype.card I)
    (hn : ∀ i, 0 ≤ v i) (hbudget : (∑ i,v i) ≤ Γ)
    (horder : ∀ i ∈ J, ∀ k ∉ J, v k ≤ v i) :
    (∑ i ∈ univ \ J,(v i)^2) ≤ Γ^2/(4*Q) := by
  classical
  have hne : (univ \ J).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff (Finset.subset_univ J),Finset.card_univ,hcard]
    omega
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (univ \ J) v hne
  let t := v i
  have ht : 0 ≤ t := hn i
  have hselect : (Q:ℝ)*t ≤ ∑ k ∈ J,v k := by
    have h := Finset.card_nsmul_le_sum (s:=J) (f:=v) (a:=t)
      (fun k hk => horder k hk i (Finset.mem_sdiff.mp hi).2)
    simpa [hcard,nsmul_eq_mul] using h
  have hsplit : (∑ k ∈ univ \ J,v k)+(∑ k ∈ J,v k)=∑ k,v k :=
    Finset.sum_sdiff (Finset.subset_univ J)
  have hrest : (∑ k ∈ univ \ J,v k) ≤ Γ-Q*t := by linarith
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  calc
    _ ≤ ∑ k ∈ univ \ J,t*v k := by
      apply Finset.sum_le_sum
      intro k hk
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hmax k hk) (hn k)
    _ = t*∑ k ∈ univ \ J,v k := by rw [Finset.mul_sum]
    _ ≤ t*(Γ-Q*t) := mul_le_mul_of_nonneg_left hrest ht
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity : 0 < 4*(Q:ℝ))).2
      nlinarith [sq_nonneg (Γ-2*Q*t)]

section Vector
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def influence (p : Poly I E) (i : I) : ℝ :=
  ∑ S : Finset I with i ∈ S, ‖p S‖^2

def rootInfluence (p : Poly I E) (i : I) : ℝ := Real.sqrt (influence p i)

theorem rootInfluence_nonneg (p : Poly I E) (i : I) : 0 ≤ rootInfluence p i :=
  Real.sqrt_nonneg _

theorem rootInfluence_sq (p : Poly I E) (i : I) :
    (rootInfluence p i)^2 = influence p i := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def omitted (J : Finset I) (p : Poly I E) : Poly I E :=
  fun S => if S ⊆ J then 0 else p S

theorem evaluate_sub_truncate (J : Finset I) (p : Poly I E) (x : I → ℝ) :
    evaluate p x - evaluate (truncate J p) x = evaluate (omitted J p) x := by
  classical
  simp only [evaluate,← Finset.sum_sub_distrib,← smul_sub]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S ⊆ J <;> simp [truncate,omitted,h]

theorem truncate_degree (J : Finset I) (p : Poly I E) (d : ℕ)
    (hp : Degree d p) : Degree d (truncate J p) := by
  intro S hS
  simp [truncate,hp S hS]

theorem omitted_degree (J : Finset I) (p : Poly I E) (d : ℕ)
    (hp : Degree d p) : Degree d (omitted J p) := by
  intro S hS
  simp [omitted,hp S hS]

theorem omitted_primitive {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] (a : I → V) (J : Finset I) (p : Poly I E)
    (hp : primitivePolynomial a p) : primitivePolynomial a (omitted J p) := by
  intro S hS; simp [omitted,hp S hS]

/-- Every omitted coefficient has a witness original coordinate outside J.
This charges its squared norm at least once, independent of any source. -/
theorem omitted_energy (J : Finset I) (p : Poly I E) :
    (∑ S, ‖omitted J p S‖^2) ≤ ∑ i ∈ univ \ J, influence p i := by
  classical
  unfold influence
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : S ⊆ J
  · simp [omitted,h]
    exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
  · have hne : ∃ i ∈ S, i ∉ J := by
      by_contra! hn
      exact h hn
    obtain ⟨i,hi,hin⟩ := hne
    have him : i ∈ univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hin⟩
    simp only [omitted,if_neg h]
    exact (by simp [hi] : ‖p S‖^2 = (if i ∈ S then ‖p S‖^2 else 0)).le.trans
      (Finset.single_le_sum (fun j hj => by split <;> positivity) him)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- Uniform-secret squared risk for the actual retained-coordinate estimator.
This is the fiber part of the scalar and Hilbert endpoints, before the
root-influence budget is established. -/
theorem truncation_source_risk (a : I → V) (p : Poly I E) (d : ℕ)
    (hp : Degree d p) (J : Finset I) :
    sourceRisk a p (truncate J (project a d p)) ≤
      (K a d : ℝ) * ∑ i ∈ univ \ J, influence (project a d p) i := by
  let g := project a d p
  have h1 : sourceRisk a p (truncate J g) =
      (∑ s : Secret V, ‖evaluate (omitted J g) (source a s)‖^2) /
        (Fintype.card (Secret V) : ℝ) := by
    unfold sourceRisk
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [← project_preserves_source a d p hp s]
    exact congrArg (fun z : E => ‖z‖^2) (evaluate_sub_truncate J g (source a s))
  rw [h1]
  exact (hilbert_source_energy a (omitted J g) d
    (omitted_degree J g d (project_degree a d p hp))
    (omitted_primitive a J g (project_primitive a d p hp))).trans
    (mul_le_mul_of_nonneg_left (omitted_energy J g) (by positivity))

/-- Composition of the proven top-set and energy lemmas with an explicitly
supplied root sum bound. NOT the manuscript's unconditional influence lemma. -/
theorem observation_from_root_budget (a : I → V) (p : Poly I E) (d Q : ℕ)
    (hp : Degree d p) (hq : 0 < Q) (hsmall : Q < Fintype.card I)
    (Γ : ℝ) (hΓ : (∑ i,rootInfluence (project a d p) i) ≤ Γ) :
    ∃ J : Finset I, J.card=Q ∧
      sourceRisk a p (truncate J (project a d p)) ≤ (K a d : ℝ)*Γ^2/(4*Q) := by
  obtain ⟨J,hJ,ho⟩ := exists_top_set (rootInfluence (project a d p)) Q hsmall.le
  refine ⟨J,hJ,?_⟩
  have ht := top_tail (rootInfluence (project a d p)) J Q Γ hq hJ hsmall
    (rootInfluence_nonneg _) hΓ ho
  simp_rw [rootInfluence_sq] at ht
  calc
    _ ≤ (K a d : ℝ)*∑ i ∈ univ \ J,influence (project a d p) i :=
      truncation_source_risk a p d hp J
    _ ≤ (K a d : ℝ)*(Γ^2/(4*Q)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

end Vector
end
end Nightfall.BinaryCharacterV1
