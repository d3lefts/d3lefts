import GSPNonlinearFiber
import GSPRelabel

namespace Nightfall.GSP.FixedCoordinate
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.Relabel Nightfall.GSP.Fano
noncomputable section

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable {X : I→Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

/-- Add a separate owner, not a merged block. -/
abbrev Blocks (U : Type) (X : I→Type) : Option I→Type
  | none => U
  | some i => X i

instance (i : Option I) : Fintype (Blocks U X i) := by cases i <;> infer_instance
instance (i : Option I) : DecidableEq (Blocks U X i) := by cases i <;> infer_instance

def extend (u : U) (x : Plant X) : Plant (Blocks U X)
  | none => u
  | some i => x i

def drop (y : Plant (Blocks U X)) : Plant X := fun i=>y (some i)

@[simp] theorem drop_extend (u : U) (x : Plant X) : drop (extend u x)=x := by
  funext i
  rfl

def extendEquiv : (U×Plant X) ≃ Plant (Blocks U X) where
  toFun t := extend t.1 t.2
  invFun y := (y none,drop y)
  left_inv := by intro t; rfl
  right_inv := by intro y; funext i; cases i <;> rfl

theorem sum_extend (f : Plant (Blocks U X)→ℝ) :
    (∑ y,f y)=∑ u : U,∑ x : Plant X,f (extend u x) := by
  rw [←Equiv.sum_comp (extendEquiv (U:=U) (X:=X)) f,Fintype.sum_prod_type]
  rfl

def fixedLaw (u : U) (p : Plant X→ℝ) (y : Plant (Blocks U X)) : ℝ :=
  if y none=u then p (drop y) else 0

theorem fixed_nonneg (u : U) (p : Plant X→ℝ) (hp : ∀ x,0≤p x) (y : Plant (Blocks U X)) :
    0≤fixedLaw u p y := by
  unfold fixedLaw
  split_ifs <;> simp_all

theorem fixed_total (u : U) (p : Plant X→ℝ) :
    (∑ y,fixedLaw u p y)=∑ x,p x := by
  rw [sum_extend]
  have h (v : U) (x : Plant X) :
      fixedLaw u p (extend v x) = if v=u then p x else 0 := by
    change (if v=u then p (drop (extend v x)) else 0)=_
    rw [drop_extend]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

theorem fixed_entropy (u : U) (p : Plant X→ℝ) :
    entropy (fixedLaw u p)=entropy p := by
  unfold entropy
  rw [sum_extend]
  have h (v : U) (x : Plant X) :
      Real.negMulLog (fixedLaw u p (extend v x)) =
        if v=u then Real.negMulLog (p x) else 0 := by
    by_cases hv : v=u <;> simp [fixedLaw,extend,drop_extend,hv]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

theorem fixed_mixture {W : Type} [Fintype W]
    (u : U) (w : W→ℝ) (Q : W→Plant X→ℝ) :
    fixedLaw u (mixture w Q)=mixture w (fun t=>fixedLaw u (Q t)) := by
  funext y
  by_cases h : y none=u <;> simp [fixedLaw,mixture,h]

theorem fixed_product (u : U) (p : Plant X→ℝ) (hp : ProductLaw p) :
    ProductLaw (fixedLaw u p) := by
  obtain ⟨q,hq,hq1,rfl⟩ := hp
  let r : (i : Option I)→Blocks U X i→ℝ
    | none,v => if v=u then 1 else 0
    | some i,v => q i v
  refine ⟨r,?_,?_,?_⟩
  · intro i v
    cases i with
    | none => by_cases hv : v=u <;> simp [r,hv]
    | some i => exact hq i v
  · intro i
    cases i with
    | none => simp [r]
    | some i => exact hq1 i
  · funext y
    unfold fixedLaw prodMass
    rw [Fintype.prod_option]
    by_cases h : y none=u <;> simp [r,h,drop]

theorem drop_mass (p : Plant (Blocks U X)→ℝ) (x : Plant X) :
    sliceMass (drop (U:=U) (X:=X)) p x=∑ u,p (extend u x) := by
  classical
  unfold sliceMass
  rw [sum_extend]
  apply Finset.sum_congr rfl
  intro u _
  simp only [drop_extend]
  simp

theorem drop_product (p : Plant (Blocks U X)→ℝ) (hp : ProductLaw p) :
    ProductLaw (sliceMass (drop (U:=U) (X:=X)) p) := by
  obtain ⟨q,hq,hq1,rfl⟩ := hp
  refine ⟨fun i=>q (some i),fun i=>hq (some i),fun i=>hq1 (some i),?_⟩
  funext x
  rw [drop_mass]
  simp only [prodMass,Fintype.prod_option,extend]
  rw [←Finset.sum_mul,hq1 none,one_mul]

theorem drop_fixed (u : U) (p : Plant X→ℝ) :
    sliceMass (drop (U:=U) (X:=X)) (fixedLaw u p)=p := by
  funext x
  rw [drop_mass]
  have h (v : U) : fixedLaw u p (extend v x)=if v=u then p x else 0 := by
    change (if v=u then p (drop (extend v x)) else 0)=_
    rw [drop_extend]
  simp_rw [h]
  simp

/-- Exact optimized information objective is unchanged by adding a
separate fixed register. Upper bound lifts product generators; lower
bound uses actual deterministic data processing and the marginal. -/
theorem wyner_fixed_eq (u : U) (p : Plant X→ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) :
    wyner (fixedLaw u p)=wyner p := by
  classical
  let q := fixedLaw u p
  have hq0 : ∀ y,0≤q y := fixed_nonneg u p hp
  have hq1 : ∑ y,q y=1 := (fixed_total u p).trans hp1
  apply le_antisymm
  · unfold wyner
    apply le_csInf
    · obtain ⟨G,hG⟩ := point_generator p hp hp1
      exact ⟨G.cost,G,rfl⟩
    · rintro a ⟨G,rfl⟩
      let H : Generator ProductLaw q :=
        { n := G.n
          w := G.w
          Q := fun t=>fixedLaw u (G.Q t)
          w_nonneg := G.w_nonneg
          w_total := G.w_total
          Q_nonneg := fun t=>fixed_nonneg u _ (G.Q_nonneg t)
          Q_total := fun t=>(fixed_total u _).trans (G.Q_total t)
          Q_allowed := fun t=>fixed_product u _ (G.Q_allowed t)
          output := by rw [←fixed_mixture,G.output] }
      have he : H.cost=G.cost := by
        unfold Generator.cost generatorInfo
        change entropy (mixture G.w (fun t=>fixedLaw u (G.Q t)))-
          (∑ t,G.w t*entropy (fixedLaw u (G.Q t)))=_
        rw [←fixed_mixture,fixed_entropy]
        simp_rw [fixed_entropy]
      rw [←he]
      apply csInf_le
      · exact ⟨0,by rintro a ⟨K,rfl⟩; exact generator_nonnegative _ K⟩
      · exact ⟨H,rfl⟩
  · unfold wyner
    apply le_csInf
    · obtain ⟨G,hG⟩ := point_generator q hq0 hq1
      exact ⟨G.cost,G,rfl⟩
    · rintro a ⟨G,rfl⟩
      let H : Generator ProductLaw p :=
        { n := G.n
          w := G.w
          Q := fun t=>sliceMass (drop (U:=U) (X:=X)) (G.Q t)
          w_nonneg := G.w_nonneg
          w_total := G.w_total
          Q_nonneg := fun t=>slice_nonneg _ _ (G.Q_nonneg t)
          Q_total := fun t=>(slice_mass_total _ _).trans (G.Q_total t)
          Q_allowed := fun t=>drop_product _ (G.Q_allowed t)
          output := by rw [←push_mixture,G.output]; exact drop_fixed u p }
      have hcost : H.cost≤G.cost :=
        generator_data_processing (drop (U:=U) (X:=X)) G.w G.Q
          G.w_nonneg G.w_total G.Q_nonneg G.Q_total
      apply le_trans _ hcost
      apply csInf_le
      · exact ⟨0,by rintro a ⟨K,rfl⟩; exact generator_nonnegative _ K⟩
      · exact ⟨H,rfl⟩

section Conditional
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def independentLaw (w : U→ℝ) (p : Plant X→ℝ) (y : Plant (Blocks U X)) : ℝ :=
  w (y none)*p (drop y)

def centerLabel (f : Plant X→Y) (y : Plant (Blocks U X)) : U×Y :=
  (y none,f (drop y))

theorem center_label_mass (w : U→ℝ) (p : Plant X→ℝ) (f : Plant X→Y) (u : U) (a : Y) :
    sliceMass (centerLabel (U:=U) f) (independentLaw w p) (u,a)=
      w u*sliceMass f p a := by
  classical
  unfold sliceMass
  rw [sum_extend]
  have h (v : U) (x : Plant X) :
      (if centerLabel f (extend v x)=(u,a) then independentLaw w p (extend v x) else 0)=
      if v=u then w u*(if f x=a then p x else 0) else 0 := by
    by_cases hv : v=u
    · subst v
      by_cases ha : f x=a <;> simp [centerLabel,independentLaw,drop_extend,extend,ha]
    · simp [centerLabel,independentLaw,drop_extend,extend,hv]
  simp_rw [h]
  rw [Finset.sum_comm]
  have he (x : Plant X) :
      (∑ v : U,if v=u then w u*(if f x=a then p x else 0) else 0) =
        w u*(if f x=a then p x else 0) := by simp
  simp_rw [he]
  rw [←Finset.mul_sum]

theorem center_conditional (w : U→ℝ) (p : Plant X→ℝ) (f : Plant X→Y) (u : U) (a : Y)
    (hw : w u≠0) (ha : sliceMass f p a≠0) :
    conditionalMass (centerLabel (U:=U) f) (independentLaw w p) (u,a)=
      fixedLaw u (conditionalMass f p a) := by
  funext y
  unfold conditionalMass
  rw [center_label_mass]
  unfold fixedLaw independentLaw centerLabel
  by_cases hu : y none=u
  · rw [if_pos hu]
    by_cases hh : f (drop y)=a
    · have hpair : (y none,f (drop y))=(u,a) := Prod.ext hu hh
      simp only [hpair,if_pos rfl,hu,hh]
      field_simp [hw,ha] <;> simp
    · simp [hu,hh]
  · simp [hu]

theorem conditional_center_wyner (w : U→ℝ) (p : Plant X→ℝ) (f : Plant X→Y)
    (hw1 : ∑ u,w u=1) (hp : ∀ x,0≤p x) :
    conditionalWyner (centerLabel (U:=U) f) (independentLaw w p)=conditionalWyner f p := by
  classical
  unfold conditionalWyner
  rw [Fintype.sum_prod_type]
  have h (u : U) (a : Y) :
      sliceMass (centerLabel (U:=U) f) (independentLaw w p) (u,a)*
        wyner (conditionalMass (centerLabel (U:=U) f) (independentLaw w p) (u,a)) =
      w u*(sliceMass f p a*wyner (conditionalMass f p a)) := by
    rw [center_label_mass]
    by_cases hu : w u=0
    · simp [hu]
    · by_cases ha : sliceMass f p a=0
      · simp [ha]
      · rw [center_conditional w p f u a hu ha,
          wyner_fixed_eq u _ (conditional_nonneg f p hp a) (conditional_total f p a ha)]
        ring
  simp_rw [h,←Finset.mul_sum]
  rw [←Finset.sum_mul,hw1,one_mul]

theorem conditional_center_entropy (w : U→ℝ) (p : Plant X→ℝ) (f : Plant X→Y)
    (hw1 : ∑ u,w u=1) :
    (∑ y,sliceMass (centerLabel (U:=U) f) (independentLaw w p) y*
      entropy (conditionalMass (centerLabel (U:=U) f) (independentLaw w p) y)) =
      ∑ a,sliceMass f p a*entropy (conditionalMass f p a) := by
  classical
  rw [Fintype.sum_prod_type]
  have h (u : U) (a : Y) :
      sliceMass (centerLabel (U:=U) f) (independentLaw w p) (u,a)*
        entropy (conditionalMass (centerLabel (U:=U) f) (independentLaw w p) (u,a)) =
      w u*(sliceMass f p a*entropy (conditionalMass f p a)) := by
    rw [center_label_mass]
    by_cases hu : w u=0
    · simp [hu]
    · by_cases ha : sliceMass f p a=0
      · simp [ha]
      · rw [center_conditional w p f u a hu ha,fixed_entropy]
        ring
  simp_rw [h,←Finset.mul_sum]
  rw [←Finset.sum_mul,hw1,one_mul]

end Conditional
end
end Nightfall.GSP.FixedCoordinate
