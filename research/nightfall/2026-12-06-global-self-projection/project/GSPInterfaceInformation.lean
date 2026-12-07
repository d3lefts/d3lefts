import GSPInterfaceMinima
import GSPRecurrentInformation
import GSPActivationMarginals

namespace Nightfall.GSP.Activation
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
noncomputable section

/-- The four actual local registers, not a refinement of the hidden
vector into separate owners. -/
abbrev ActBlocks (n : ℕ) : Option (Fin 3) → Type
  | none => Fin n → F
  | some _ => F

instance (n : ℕ) (i : Option (Fin 3)) : Fintype (ActBlocks n i) := by
  cases i <;> unfold ActBlocks <;> infer_instance
instance (n : ℕ) (i : Option (Fin 3)) : DecidableEq (ActBlocks n i) := by
  cases i <;> unfold ActBlocks <;> infer_instance
instance (n : ℕ) (i : Option (Fin 3)) : AddCommGroup (ActBlocks n i) := by
  cases i <;> unfold ActBlocks <;> infer_instance
instance (n : ℕ) (i : Option (Fin 3)) : Module F (ActBlocks n i) := by
  cases i <;> unfold ActBlocks <;> infer_instance

def actPack (n : ℕ) (x : Plant (ActBlocks n)) : State (Fin n) :=
  ⟨x (some 0),x (some 1),x (some 2),x none⟩

def actUnpack (n : ℕ) (s : State (Fin n)) : Plant (ActBlocks n)
  | none => s.x
  | some i => if i=0 then s.c else if i=1 then s.a else s.b

theorem actPack_unpacked (n : ℕ) (s : State (Fin n)) :
    actPack n (actUnpack n s)=s := by
  cases s; rfl

theorem actUnpack_packed (n : ℕ) (x : Plant (ActBlocks n)) :
    actUnpack n (actPack n x)=x := by
  funext i
  cases i with
  | none => rfl
  | some j => fin_cases j <;> rfl

def rRow (n : ℕ) : Plant (ActBlocks n) →ₗ[F] F×F where
  toFun x := restrictedLabel (actPack n x)
  map_add' := by
    intro x y
    apply Prod.ext
    · rfl
    · change (x (some 1)+y (some 1))+(x (some 2)+y (some 2))=_
      change _=(x (some 1)+x (some 2))+(y (some 1)+y (some 2))
      abel
  map_smul' := by
    intro a x
    apply Prod.ext
    · rfl
    · change a*x (some 1)+a*x (some 2)=a*(x (some 1)+x (some 2))
      ring

def bRow (n : ℕ) : Plant (ActBlocks n) →ₗ[F] F×F×(Fin n→F) where
  toFun x := brokenLabel (actPack n x)
  map_add' := by
    intro x y
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change (x (some 1)+y (some 1))+(x (some 2)+y (some 2))=_
        change _=(x (some 1)+x (some 2))+(y (some 1)+y (some 2))
        abel
      · rfl
  map_smul' := by
    intro a x
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change a*x (some 1)+a*x (some 2)=a*(x (some 1)+x (some 2))
        ring
      · rfl

theorem rRow_surj (n : ℕ) : Function.Surjective (rRow n) := by
  intro y
  exact ⟨actUnpack n ⟨y.1,y.2,0,0⟩,by
    change restrictedLabel (actPack n (actUnpack n _))=y
    rw [actPack_unpacked]
    simp [restrictedLabel]⟩

theorem bRow_surj (n : ℕ) : Function.Surjective (bRow n) := by
  intro y
  exact ⟨actUnpack n ⟨y.1,y.2.1,0,y.2.2⟩,by
    change brokenLabel (actPack n (actUnpack n _))=y
    rw [actPack_unpacked]
    simp [brokenLabel]⟩

def rLocal (n : ℕ) : (i : Option (Fin 3))→ActBlocks n i→ActBlocks n i
  | none,_ => 0
  | some _,x => x

theorem rRow_local (n : ℕ) (x : Plant (ActBlocks n)) :
    rRow n (fun i=>rLocal n i (x i))=rRow n x := rfl

/-- The local predictive labels have exactly the printed fibers:
only the microscopic register is discarded in the restricted case. -/
theorem rRow_moves (n : ℕ) (x y : Plant (ActBlocks n))
    (h : rRow n x=rRow n y) (hm : ∃ i,∀ j,j≠i→x j=y j) :
    (fun i=>rLocal n i (x i))=(fun i=>rLocal n i (y i)) := by
  obtain ⟨i,hi⟩ := hm
  funext j
  by_cases hj : j=i
  · subst j
    cases i with
    | none => rfl
    | some i =>
      have hc := congrArg Prod.fst h
      have hab := congrArg Prod.snd h
      change x (some 0)=y (some 0) at hc
      change x (some 1)+x (some 2)=y (some 1)+y (some 2) at hab
      fin_cases i
      · exact hc
      · change x (some 1)=y (some 1)
        rw [hi (some 2) (by decide)] at hab
        exact add_right_cancel hab
      · change x (some 2)=y (some 2)
        rw [hi (some 1) (by decide)] at hab
        exact add_left_cancel hab
  · rw [hi j hj]

theorem bRow_moves (n : ℕ) (x y : Plant (ActBlocks n))
    (h : bRow n x=bRow n y) (hm : ∃ i,∀ j,j≠i→x j=y j) : x=y := by
  have hr : rRow n x=rRow n y := by
    exact Prod.ext (congrArg (fun z : F×F×(Fin n→F)=>z.1) h)
      (congrArg (fun z : F×F×(Fin n→F)=>z.2.1) h)
  have he := rRow_moves n x y hr hm
  funext i
  cases i with
  | none => exact congrArg (fun z=>z.2.2) h
  | some i => exact congrFun he (some i)

theorem rLocal_entropy (n : ℕ) (i : Option (Fin 3)) :
    entropy (sliceMass (rLocal n i) (uniform (ActBlocks n i))) =
      if i=none then 0 else Real.log 2 := by
  classical
  cases i with
  | none =>
    simp only [if_pos rfl]
    apply entropy_concentrated _ 0 (slice_nonneg _ _ (uniform_nonnegative _))
      ((slice_mass_total _ _).trans (uniform_total _))
    intro x hx
    unfold sliceMass
    simp [rLocal,Ne.symm hx]
  | some i =>
    change entropy (sliceMass (id : F→F) (uniform F))=Real.log 2
    have he : sliceMass (id : F→F) (uniform F)=uniform F := by
      funext x
      simp [sliceMass]
    rw [he,uniform_entropy]
    simp [F]

theorem restricted_wyner_82 (n : ℕ) :
    conditionalWyner (fun x=>restrictedLabel (actPack n x))
      (uniform (Plant (ActBlocks n)))=Real.log 2 := by
  classical
  have h := independent_label_identity (fun i : Option (Fin 3)=>uniform (ActBlocks n i))
    (fun i=>uniform_nonnegative _) (fun i=>uniform_total _) (rLocal n) (rRow n)
    (fun x y _ _ he hm=>rRow_moves n x y
      (by simpa only [rRow_local] using he) hm)
  simp_rw [rRow_local,rLocal_entropy,uniform_product] at h
  rw [uniform_linear_image _ (rRow_surj n),uniform_entropy] at h
  have hcard : Fintype.card (F×F)=2^2 := by decide
  rw [hcard,Nat.cast_pow,Real.log_pow] at h
  simp [Fintype.sum_option,Fin.sum_univ_three] at h
  change conditionalWyner (rRow n) (uniform (Plant (ActBlocks n)))=_
  linarith

theorem broken_wyner_82 (n : ℕ) :
    conditionalWyner (fun x=>brokenLabel (actPack n x))
      (uniform (Plant (ActBlocks n)))=Real.log 2 := by
  classical
  have h := independent_label_identity (fun i : Option (Fin 3)=>uniform (ActBlocks n i))
    (fun i=>uniform_nonnegative _) (fun i=>uniform_total _)
    (fun i (x : ActBlocks n i)=>x) (bRow n)
    (fun x y _ _ he hm=>bRow_moves n x y he hm)
  have he (i : Option (Fin 3)) :
      sliceMass (id : ActBlocks n i→ActBlocks n i) (uniform (ActBlocks n i))=
        uniform (ActBlocks n i) := by
    funext x; simp [sliceMass]
  change conditionalWyner (bRow n) (prodMass (fun i=>uniform (ActBlocks n i)))=_ at h
  simp_rw [show ∀ i : Option (Fin 3),(fun x : ActBlocks n i=>x)=id from fun _=>rfl,
    he,uniform_entropy,uniform_product] at h
  rw [uniform_linear_image _ (bRow_surj n),uniform_entropy] at h
  have hc : Fintype.card (F×F×(Fin n→F))=2^(n+2) := by
    simp [F,pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] <;> ring
  rw [hc,Nat.cast_pow,Real.log_pow] at h
  have h0 : Fintype.card (ActBlocks n none)=2^n := by simp [ActBlocks,F]
  have hs (i : Fin 3) : Fintype.card (ActBlocks n (some i))=2 := by
    change Fintype.card F=2
    decide
  rw [Fintype.sum_option,h0,Nat.cast_pow,Real.log_pow] at h
  simp_rw [hs] at h
  simp at h
  change conditionalWyner (bRow n) (uniform (Plant (ActBlocks n)))=_
  rw [h]
  push_cast
  ring

/-- Three interface-dependent information/closure overhead pairs in
bits. The full interface label is the entire original local tuple. -/
theorem interface_information_82 (n : ℕ) :
    conditionalWyner (fun x=>restrictedLabel (actPack n x))
      (uniform (Plant (ActBlocks n)))/Real.log 2=1 ∧
    conditionalWyner (fun x=>brokenLabel (actPack n x))
      (uniform (Plant (ActBlocks n)))/Real.log 2=1 ∧
    conditionalWyner (id : Plant (ActBlocks n)→Plant (ActBlocks n))
      (uniform (Plant (ActBlocks n)))=0 ∧
    n+3-3=n ∧ n+3-(n+3)=0 := by
  have hl : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  refine ⟨by rw [restricted_wyner_82,div_self hl],
    by rw [broken_wyner_82,div_self hl],?_,by omega,by omega⟩
  have h := independent_label_identity (fun i : Option (Fin 3)=>uniform (ActBlocks n i))
    (fun i=>uniform_nonnegative _) (fun i=>uniform_total _)
    (fun i (x : ActBlocks n i)=>x) (id : Plant (ActBlocks n)→Plant (ActBlocks n))
    (fun x y _ _ he _=>he)
  have hpush (i : Option (Fin 3)) :
      sliceMass (id : ActBlocks n i→ActBlocks n i) (uniform (ActBlocks n i))=
      uniform (ActBlocks n i) := by funext x; simp [sliceMass]
  have hglobal : sliceMass (id : Plant (ActBlocks n)→Plant (ActBlocks n))
      (prodMass (fun i=>uniform (ActBlocks n i)))=
        prodMass (fun i=>uniform (ActBlocks n i)) := by funext x; simp [sliceMass]
  change conditionalWyner (id : Plant (ActBlocks n)→Plant (ActBlocks n))
    (prodMass (fun i=>uniform (ActBlocks n i)))=_ at h
  simp_rw [show ∀ i : Option (Fin 3),(fun x : ActBlocks n i=>x)=id from fun _=>rfl,
    hpush,hglobal,entropy_product _ (fun i=>uniform_nonnegative _) (fun i=>uniform_total _),
    sub_self] at h
  simpa only [uniform_product] using h

end
end Nightfall.GSP.Activation
