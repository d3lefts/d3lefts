import MixedAmplitude

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem high_distance_primitive (a : I→V) (d : ℕ)
    (h : ∀ S : Finset I, S.Nonempty → S.card≤2*d → frequency a S≠0)
    (S : Finset I) (hs : S.card≤d) : primitive a S := by
  apply (primitive_iff_no_zero a S).2
  intro R hR hn
  exact h R hn (by have := Finset.card_le_card hR; omega)

theorem high_distance_frequency_inj (a : I→V) (d : ℕ)
    (h : ∀ S : Finset I, S.Nonempty → S.card≤2*d → frequency a S≠0)
    (A B : Finset I) (ha : A.card≤d) (hb : B.card≤d)
    (he : frequency a A=frequency a B) : A=B := by
  classical
  by_contra hn
  have hz : frequency a (supportXor A B)=0 :=
    Nightfall.StructuralInformation.TensorSymmetricDifferenceXor.equal_sums_imply_zero_symmetric_difference
      two_add_zero A B a he
  have hc := supportXor_card A B
  have hne : (supportXor A B).Nonempty := by
    by_contra hh
    have hh' := Finset.not_nonempty_iff_eq_empty.mp hh
    apply hn
    ext i
    have hi : i∉supportXor A B := by rw [hh']; simp
    simp only [supportXor,Finset.mem_union,Finset.mem_sdiff] at hi
    tauto
  exact h _ hne (by omega) hz

theorem K_ge_one (a : I→V) (d : ℕ) : 1≤K a d := by
  have hp : primitive a (∅:Finset I) := (primitive_iff_no_zero a ∅).2 (by simp)
  have hm : (∅:Finset I)∈fiber a d (0:V) := by simp [fiber,frequency,hp]
  exact (Finset.card_pos.mpr ⟨_,hm⟩).trans_le
    (Finset.le_sup (f:=fun v : V=>(fiber a d v).card) (Finset.mem_univ 0))

theorem high_distance_K (a : I→V) (d : ℕ)
    (h : ∀ S : Finset I, S.Nonempty → S.card≤2*d → frequency a S≠0) : K a d=1 := by
  apply le_antisymm _ (K_ge_one a d)
  unfold K
  apply Finset.sup_le
  intro v _
  apply Finset.card_le_one.mpr
  intro A ha B hb
  have hA := (Finset.mem_filter.mp ha).2
  have hB := (Finset.mem_filter.mp hb).2
  exact high_distance_frequency_inj a d h A B hA.1 hB.1 (hA.2.2.trans hB.2.2.symm)

section Vector
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem project_eq_of_independent (a : I→V) (p : Poly I E) (d : ℕ)
    (hp : Degree d p) (h : ∀ S : Finset I,S.card≤d→primitive a S) :
    project a d p=p := by
  apply project_fixed a d p
  intro S hs
  exact hp S (by by_contra! hc; exact hs (h S hc))

theorem project_high_distance (a : I→V) (p : Poly I E) (d : ℕ)
    (hp : Degree d p)
    (h : ∀ S : Finset I,S.Nonempty→S.card≤2*d→frequency a S≠0) :
    project a d p=p :=
  project_eq_of_independent a p d hp (high_distance_primitive a d h)

theorem distinct_nonzero_small_support (a : I→V) (hi : Function.Injective a)
    (hn : ∀ i,a i≠0) (S : Finset I) (hS : S.card≤2) : primitive a S := by
  apply (primitive_iff_no_zero a S).2
  intro R hR hne hz
  have hc := Finset.card_le_card hR
  obtain ⟨i,hiR⟩ := hne
  let U := R.erase i
  have hu : U.card+1=R.card := Finset.card_erase_add_one hiR
  have he : insert i U=R := Finset.insert_erase hiR
  have hni : i∉U := by simp [U]
  by_cases hU : U.Nonempty
  · obtain ⟨j,hj⟩ := hU
    have hu1 : U.card=1 := by have := Finset.card_pos.mpr hU; omega
    have hsingle : U={j} := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.singleton_subset_iff.mpr hj
      · simp [hu1]
    have hij : i≠j := fun e=>hni (e.symm ▸ hj)
    rw [← he,hsingle,frequency,Finset.sum_insert (by simp [hij]),Finset.sum_singleton] at hz
    have hh : a i=a j := by
      calc
        a i = a i+(a j+a j) := by rw [two_add_zero,add_zero]
        _ = a j := by rw [← add_assoc,hz,zero_add]
    exact hij (hi hh)
  · have hU0 := Finset.not_nonempty_iff_eq_empty.mp hU
    rw [← he,hU0] at hz
    exact hn i (by simpa [frequency] using hz)

theorem small_degree_projection (a : I→V) (hi : Function.Injective a)
    (hn : ∀ i,a i≠0) (p : Poly I E) (d : ℕ) (hd : d≤2) (hp : Degree d p) :
    project a d p=p :=
  project_eq_of_independent a p d hp (fun S hS=>distinct_nonzero_small_support a hi hn S (hS.trans hd))

def signChange (z : I→ℝ) (p : Poly I E) : Poly I E :=
  fun S=>(∏ i∈S,z i) • p S

theorem signChange_eval (z x : I→ℝ) (p : Poly I E) :
    evaluate (signChange z p) x=evaluate p (fun i=>z i*x i) := by
  unfold evaluate signChange
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_mul_distrib,smul_smul,mul_comm]

theorem signChange_involutive (z : I→ℝ) (hz : SignCube z) (p : Poly I E) :
    signChange z (signChange z p)=p := by
  funext S
  unfold signChange
  rw [smul_smul,← Finset.prod_mul_distrib]
  simp [sign_square z hz]

theorem signChange_degree (z : I→ℝ) (p : Poly I E) (d : ℕ) (hp : Degree d p) :
    Degree d (signChange z p) := by
  intro S hS; simp [signChange,hp S hS]

theorem signChange_bounded (z : I→ℝ) (hz : SignCube z) (p : Poly I E) (B : ℝ)
    (hp : Bounded p B) : Bounded (signChange z p) B := by
  intro x hx
  rw [signChange_eval]
  apply hp
  intro i
  rcases hz i with h|h <;> rcases hx i with k|k <;> simp [h,k]

def affineProject (a : I→V) (d : ℕ) (z : I→ℝ) (p : Poly I E) : Poly I E :=
  signChange z (project a d (signChange z p))

theorem affine_projection (a : I→V) (d : ℕ) (z : I→ℝ) (hz : SignCube z)
    (p : Poly I E) (hp : Degree d p) :
    Degree d (affineProject a d z p) ∧
    primitivePolynomial a (affineProject a d z p) ∧
    affineProject a d z (affineProject a d z p)=affineProject a d z p ∧
    (∀ s, evaluate (affineProject a d z p) (fun i=>z i*source a s i)=
      evaluate p (fun i=>z i*source a s i)) ∧
    (∀ B,Bounded p B→Bounded (affineProject a d z p) (W d*B)) := by
  have hpd := signChange_degree z p d hp
  refine ⟨signChange_degree z _ d (project_degree a d _ hpd),?_,?_,?_,?_⟩
  · intro S hS
    simp [affineProject,signChange,project_primitive a d _ hpd S hS]
  · unfold affineProject
    rw [signChange_involutive z hz,project_idempotent a d _ hpd]
  · intro s
    unfold affineProject
    rw [signChange_eval]
    have he : (fun i=>z i*(z i*source a s i))=source a s := by
      funext i; rw [← mul_assoc,sign_square z hz,one_mul]
    rw [he,project_preserves_source a d _ hpd,signChange_eval]
  · intro B hB
    exact signChange_bounded z hz _ _ (hilbert_projection_bound a d _ B hpd
      (signChange_bounded z hz p B hB))
end Vector

/-- The supremum over finite events equals positive excess mass. -/
theorem tv_event_sup (μ ν : Law I) :
    IsGreatest {r : ℝ | ∃ S : Finset I,r=|∑ i∈S,(ν.weight i-μ.weight i)|} (tvPositive μ ν) := by
  classical
  let S := univ.filter (fun i : I=>μ.weight i≤ν.weight i)
  let t := fun i : I=>ν.weight i-μ.weight i
  have ht : ∑ i,t i=0 := by simp [t,Finset.sum_sub_distrib,μ.mass,ν.mass]
  have hs : ∑ i∈S,t i=tvPositive μ ν := by
    unfold tvPositive
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : μ.weight i≤ν.weight i
    · simp [S,t,h,max_eq_right (sub_nonneg.mpr h)]
    · simp [S,t,h,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
  have hpos : 0≤tvPositive μ ν := Finset.sum_nonneg (fun _ _=>le_max_left _ _)
  refine ⟨⟨S,by rw [hs,abs_of_nonneg hpos]⟩,?_⟩
  rintro r ⟨R,rfl⟩
  have hu (U : Finset I) : (∑ i∈U,t i)≤tvPositive μ ν := by
    calc
      _ ≤ ∑ i∈U,max 0 (t i) := Finset.sum_le_sum (fun _ _=>le_max_right _ _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _=>le_max_left _ _)
  have hr := hu R
  have hc := hu (univ\R)
  have he := Finset.sum_sdiff (f:=t) (Finset.subset_univ R)
  rw [ht] at he
  exact abs_le.mpr ⟨by linarith,hr⟩

def discrepancy (μ ν : Law (SignAssignment I)) (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ p : Poly I ℝ, Degree k p ∧
    (∀ x,SignCube x→evaluate p x∈Set.Icc (0:ℝ) 1) ∧
    r=|expect ν (fun x=>evaluate p (toSigns x))-expect μ (fun x=>evaluate p (toSigns x))|}

theorem discrepancy_is_bound (μ ν : Law (SignAssignment I)) (k : ℕ) :
    DiscrepancyBound μ ν k (discrepancy μ ν k) := by
  intro p hp hb
  unfold discrepancy
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro r ⟨g,hg,hbg,rfl⟩
    have hλ (λ : Law (SignAssignment I)) :
        expect λ (fun x=>evaluate g (toSigns x))∈Set.Icc (0:ℝ) 1 := by
      refine ⟨Finset.sum_nonneg (fun x _=>mul_nonneg (λ.nonneg x) (hbg _ (toSigns_cube x)).1),?_⟩
      calc
        _ ≤ ∑ x,λ.weight x*1 := Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hbg _ (toSigns_cube x)).2 (λ.nonneg x))
        _ = 1 := by simpa using λ.mass
    exact abs_le.mpr ⟨by linarith [(hλ μ).2,(hλ ν).1],by linarith [(hλ μ).1,(hλ ν).2]⟩
  · exact ⟨p,hp,hb,rfl⟩

theorem degree_zero_transfer (p : Poly I ℝ) (hp : Degree 0 p)
    (ν : Law (SignAssignment I)) :
    expect ν (fun x=>(evaluate p (toSigns x)-p ∅)^2)=0 := by
  simp [expect,degree_zero_constant p hp]

/-- Gamma midpoint bound applied at the shifted argument supplies the
other linear-in-rank inequality. -/
theorem sphereA_inv_sq_lower (r : ℕ) (hr : 0<r) :
    Real.pi*(r:ℝ)^2/(2*((r:ℝ)+1))≤(sphereA r)⁻¹^2 := by
  let x : ℝ := (r:ℝ)/2
  have hx : 0<x := by dsimp [x]; positivity
  have h := gamma_midpoint (x+1/2) (by positivity)
  rw [show x+1/2+1/2=x+1 by ring,Real.Gamma_add_one hx.ne'] at h
  have hG := Real.Gamma_pos_of_pos hx
  have hH := Real.Gamma_pos_of_pos (show 0<x+1/2 by positivity)
  have hpi := Real.pi_pos
  unfold sphereA
  rw [inv_div,div_pow,mul_pow,Real.sq_sqrt Real.pi_nonneg]
  have he : ((r:ℝ)+1)/2=x+1/2 := by dsimp [x]; ring
  rw [he,show (r:ℝ)/2=x from rfl]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hh := mul_le_mul_of_nonneg_left h (show 0≤4*Real.pi by positivity)
  dsimp [x] at hh ⊢
  nlinarith only [hh]

end
end Nightfall.BinaryCharacterV1
