import AdaptiveSpectralRestorationRepair

/-! Concrete dual separation and conditional character cancellation for
arbitrary invariant finite masses. No conditional-independence assumption. -/
set_option maxHeartbeats 5000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dot (v x : Word ι) : K := ∑ i, v i * x i

theorem dot_add_left (v w x : Word ι) : dot (v+w) x = dot v x+dot w x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right (v x y : Word ι) : dot v (x+y) = dot v x+dot v y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_smul_left (a : K) (v x : Word ι) : dot (a • v) x = a*dot v x := by
  simp [dot,smul_eq_mul,mul_assoc,Finset.mul_sum]

def annihilator (D : Submodule K (Word ι)) : Submodule K (Word ι) where
  carrier := {x | ∀ v ∈ D, dot v x = 0}
  zero_mem' := by simp [dot]
  add_mem' := by intro a b ha hb v hv; rw [dot_add_right,ha v hv,hb v hv,add_zero]
  smul_mem' := by
    intro a x hx v hv
    have h : dot v (a • x) = a*dot v x := by
      simp [dot,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h,hx v hv,mul_zero]

theorem linear_form_dot (F : Word ι →ₗ[K] K) (v : Word ι) :
    F v = dot v (fun i => F (Pi.single i 1)) := by
  classical
  have h : v = ∑ i, v i • (Pi.single i (1:K) : Word ι) := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  calc
    F v = F (∑ i, v i • (Pi.single i (1:K) : Word ι)) := congrArg F h
    _ = _ := by simp [dot,smul_eq_mul]

theorem dot_mask (A : Finset ι) (v x : Word ι) :
    dot (eraseRead A v) x = dot v (eraseRead A x) := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [eraseRead_apply,hi]

/-- Separation in the actual residual dual: any unread word outside it
has a witness translation preserving all previously read bits. -/
theorem residual_separate (D : Submodule K (Word ι)) (A : Finset ι)
    (w : Word ι) (hw : ∀ i ∈ A, w i = 0) (hn : w ∉ residual D A) :
    ∃ z ∈ annihilator D, (∀ i ∈ A, z i = 0) ∧ dot w z = 1 := by
  classical
  obtain ⟨F,hFw,hF⟩ := Submodule.exists_le_ker_of_notMem hn
  let x : Word ι := fun i => F (Pi.single i 1)
  let z := eraseRead A x
  have hfix : eraseRead A w = w := by
    ext i
    by_cases hi : i ∈ A <;> simp [eraseRead_apply,hi,hw]
  refine ⟨z,?_,?_,?_⟩
  · intro v hv
    have hm : eraseRead A v ∈ residual D A := Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    have hz : F (eraseRead A v) = 0 := LinearMap.mem_ker.mp (hF hm)
    rw [linear_form_dot] at hz
    change dot v (eraseRead A x) = 0
    rw [← dot_mask]
    exact hz
  · intro i hi
    simp [z,eraseRead_apply,hi]
  · change dot w (eraseRead A x) = 1
    rw [← dot_mask,hfix,← linear_form_dot F w]
    exact nonzero_eq_one _ hFw

/-- The converse inclusion, directly from a lifted dual word. -/
theorem residual_annihilates (D : Submodule K (Word ι)) (A : Finset ι)
    (w : Word ι) (hw : w ∈ residual D A)
    (z : Word ι) (hz : z ∈ annihilator D) (hread : ∀ i ∈ A, z i = 0) :
    dot w z = 0 := by
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
  have he : eraseRead A z = z := by
    ext i
    by_cases hi : i ∈ A <;> simp [eraseRead_apply,hi,hread]
  rw [dot_mask,he]
  exact hz v hv

/-- The dual of the dual is the original binary code. -/
theorem annihilator_involutive (C : Submodule K (Word ι)) :
    annihilator (annihilator C) = C := by
  classical
  have hcomm (v w : Word ι) : dot v w = dot w v := by
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply le_antisymm
  · intro w hw
    by_contra hn
    obtain ⟨F,hFw,hF⟩ := Submodule.exists_le_ker_of_notMem hn
    let z : Word ι := fun i => F (Pi.single i 1)
    have hz : z ∈ annihilator C := by
      intro v hv
      have h : F v = 0 := LinearMap.mem_ker.mp (hF hv)
      rw [linear_form_dot] at h
      exact h
    have h := hw z hz
    rw [hcomm,← linear_form_dot F w] at h
    exact hFw h
  · intro w hw z hz
    rw [hcomm]
    exact hz w hw

noncomputable def signK (a : K) : ℝ := if a=0 then 1 else -1

theorem signK_add (a b : K) : signK (a+b) = signK a*signK b := by
  let s : K → ℤ := fun a => if a=0 then 1 else -1
  have h : ∀ x y : K,s (x+y)=s x*s y := by decide
  have hr := congrArg (fun z : ℤ => (z:ℝ)) (h a b)
  simpa [s,signK,Int.cast_ite,Int.cast_mul] using hr

theorem signK_sq (a : K) : signK a ^ 2 = 1 := by
  unfold signK
  split_ifs <;> norm_num

noncomputable def character (w x : Word ι) : ℝ := signK (dot w x)

theorem character_translate (w x z : Word ι) :
    character w (x+z) = character w x*character w z := by
  simp [character,dot_add_right,signK_add]

def invariantMass (C : Submodule K (Word ι)) (p : Word ι → ℝ) : Prop :=
  ∀ z ∈ C, ∀ x, p (x+z)=p x

noncomputable def cylinderMass (p : Word ι → ℝ) (A : Finset ι) (h : Word ι)
    (x : Word ι) : ℝ := if ∀ i ∈ A, x i=h i then p x else 0

theorem cylinder_invariant (C : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : invariantMass C p) (A : Finset ι) (h : Word ι) (z : Word ι)
    (hz : z ∈ C) (hread : ∀ i ∈ A, z i = 0) (x : Word ι) :
    cylinderMass p A h (x+z) = cylinderMass p A h x := by
  classical
  have he : (∀ i ∈ A, (x+z) i=h i) ↔ (∀ i ∈ A, x i=h i) := by
    simp only [Pi.add_apply]
    constructor <;> intro hh i hi <;> simpa [hread i hi] using hh i hi
  simp only [cylinderMass,he,hp z hz x]

/-- A conditional cylinder has zero character moment whenever its
unread frequency is outside the projected dual. Works on arbitrary
invariant masses, so mixtures and zero-mass histories need no division. -/
theorem cylinder_character_zero (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : invariantMass (annihilator D) p) (A : Finset ι) (h w : Word ι)
    (hw : ∀ i ∈ A, w i=0) (hn : w ∉ residual D A) :
    ∑ x, cylinderMass p A h x * character w x = 0 := by
  classical
  obtain ⟨z,hz,hread,hdot⟩ := residual_separate D A w hw hn
  let e : Word ι ≃ Word ι :=
    { toFun := fun x => x+z
      invFun := fun x => x-z
      left_inv := by intro x; change x+z-z=x; exact add_sub_cancel_right x z
      right_inv := by intro x; change x-z+z=x; exact sub_add_cancel x z }
  have he := Equiv.sum_comp e (fun x => cylinderMass p A h x * character w x)
  have hsign : character w z = -1 := by simp [character,hdot,signK]
  have hsum : (∑ x, cylinderMass p A h (x+z)*character w (x+z)) =
      -(∑ x, cylinderMass p A h x*character w x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [cylinder_invariant _ p hp A h z hz hread x,character_translate,hsign]
    ring
  change (∑ x, cylinderMass p A h (x+z)*character w (x+z)) = _ at he
  rw [hsum] at he
  linarith

theorem clean_low_moment_zero (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : invariantMass (annihilator D) p) (A : Finset ι) (h w : Word ι)
    (d m : ℕ) (hclean : Clean D A d m)
    (hw : ∀ i ∈ A, w i=0) (hn : w ≠ 0)
    (hwt : (support w).card ≤ 2*d-2) :
    ∑ x, cylinderMass p A h x * character w x = 0 := by
  apply cylinder_character_zero D p hp A h w hw
  intro hm
  exact (not_lt_of_ge hwt) (hclean.1 w hm hn)

#print axioms residual_separate
#print axioms residual_annihilates
#print axioms annihilator_involutive
#print axioms cylinder_character_zero
#print axioms clean_low_moment_zero
end Nightfall.AdaptiveSpectralRestoration
