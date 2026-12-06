import GSPScalar

namespace Nightfall.GSP.Scalar

open scoped BigOperators

variable {K I G B : Type} [Field K] [Fintype G] [DecidableEq G]

def supportPart (group : I → G) (g : G) : Submodule K (I → K) where
  carrier := {v | ∀ i,group i≠g → v i=0}
  zero_mem' := by
    change ∀ i, group i ≠ g → (0 : I → K) i = 0
    intro i hi
    rfl
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  smul_mem' := by intro a x hx i hi; simp [hx i hi]

def projectionLinear (group : I → G) (g : G) : (I → K) →ₗ[K] (I → K) where
  toFun := projection group g
  map_add' := by intro x y; funext i; by_cases hi : group i=g <;> simp [projection,hi]
  map_smul' := by intro a x; funext i; by_cases hi : group i=g <;> simp [projection,hi]

theorem projection_supported (group : I → G) (g : G) (x : I → K) :
    projection group g x∈supportPart group g := by
  intro i hi
  simp [projection,hi]

theorem projection_self (group : I → G) (g : G) (x : I → K)
    (hx : x∈supportPart group g) : projection group g x=x := by
  funext i
  by_cases hi : group i=g
  · simp [projection,hi]
  · simp [projection,hi,hx i hi]

theorem projection_other (group : I → G) (g h : G) (hne : g≠h)
    (x : I → K) (hx : x∈supportPart group h) : projection group g x=0 := by
  funext i
  by_cases hi : group i=g
  · have hh : group i≠h := hi ▸ hne
    simp [projection,hi,hx i hh]
  · simp [projection,hi]

def groupedPart (group : I → G) (W : Submodule K (I → K)) (g : G) :
    Submodule K (I → K) := W⊓supportPart group g

noncomputable def groupedDecomposition (group : I → G) (W : Submodule K (I → K))
    (hW : ∀ g v,v∈W → projection group g v∈W) :
    W ≃ₗ[K] ((g : G) → groupedPart group W g) where
  toFun v g := ⟨projection group g v.val,
    ⟨hW g v.val v.property,projection_supported group g v.val⟩⟩
  invFun p := ⟨∑ g,(p g).val,W.sum_mem (fun g _ => (p g).property.1)⟩
  left_inv v := by
    apply Subtype.ext
    exact projection_sum group v.val
  right_inv p := by
    funext g
    apply Subtype.ext
    change projectionLinear group g (∑ h,(p h).val)=(p g).val
    rw [map_sum,Finset.sum_eq_single g]
    · exact projection_self group g _ (p g).property.2
    · intro h hh hne
      exact projection_other group g h (Ne.symm hne) _ (p h).property.2
    · simp
  map_add' := by
    intro v w
    funext g
    apply Subtype.ext
    exact map_add (projectionLinear group g) v.val w.val
  map_smul' := by
    intro a v
    funext g
    apply Subtype.ext
    exact map_smul (projectionLinear group g) a v.val

theorem grouped_rank [Fintype I] (group : I → G) (W : Submodule K (I → K))
    (hW : ∀ g v,v∈W → projection group g v∈W) :
    Module.finrank K W=∑ g,Module.finrank K (groupedPart group W g) := by
  have h := (groupedDecomposition group W hW).finrank_eq
  rw [Module.finrank_pi_fintype] at h
  exact h

theorem scalar_invariance_rank [Fintype I]
    (group : I → G) (lam : B → G → K) (W : Submodule K (I → K))
    (hW : ∀ b v,v∈W → diagonal group lam b v∈W)
    (sep : ∀ g h,g≠h → ∃ b,lam b g≠lam b h) :
    Module.finrank K W=∑ g,Module.finrank K (groupedPart group W g) :=
  grouped_rank group W (fun g v hv => projection_mem group lam W hW sep g v hv)

abbrev CollisionState (K : Type) := (K×K)×K
def collisionStep (s : CollisionState K) : CollisionState K :=
  ((s.1.1+s.1.2+s.2,s.1.2),s.2)
def collisionInverse (s : CollisionState K) : CollisionState K :=
  ((s.1.1-s.1.2-s.2,s.1.2),s.2)

theorem collision_bijective : Function.Bijective (collisionStep (K:=K)) := by
  have hl : Function.LeftInverse (collisionInverse (K:=K)) collisionStep := by
    intro s
    rcases s with ⟨⟨c,a⟩,b⟩
    simp [collisionInverse,collisionStep]
    ring
  have hr : Function.RightInverse (collisionInverse (K:=K)) collisionStep := by
    intro s
    rcases s with ⟨⟨c,a⟩,b⟩
    simp [collisionInverse,collisionStep]
    ring
  exact ⟨hl.injective,hr.surjective⟩

def collisionMode (lam : B → K) : Sum Unit B → CollisionState K → CollisionState K
  | .inl _,s => collisionStep s
  | .inr b,s => ((lam b*s.1.1,lam b*s.1.2),lam b*s.2)

def collisionLabel (s : CollisionState K) : K×K := (s.1.1,s.1.2+s.2)
def collisionLabelMode (lam : B → K) : Sum Unit B → K×K → K×K
  | .inl _,s => (s.1+s.2,s.2)
  | .inr b,s => (lam b*s.1,lam b*s.2)

theorem collision_mode_factor (lam : B → K) (m : Sum Unit B) (s : CollisionState K) :
    collisionLabel (collisionMode lam m s)=collisionLabelMode lam m (collisionLabel s) := by
  cases m with
  | inl m => simp [collisionLabel,collisionMode,collisionStep,collisionLabelMode,add_assoc]
  | inr m => simp [collisionLabel,collisionMode,collisionLabelMode,mul_add]

theorem collision_word_factor (lam : B → K) (w : List (Sum Unit B)) (s : CollisionState K) :
    collisionLabel (run (collisionMode lam) w s)=
      run (collisionLabelMode lam) w (collisionLabel s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change collisionLabel (run (collisionMode lam) w (collisionMode lam a s))=
      run (collisionLabelMode lam) w (collisionLabelMode lam a (collisionLabel s))
    rw [ih,collision_mode_factor]

theorem collision_trace_iff (lam : B → K) (s t : CollisionState K) :
    TraceEq (collisionMode lam) (fun s => s.1.1) s t ↔
      collisionLabel s=collisionLabel t := by
  constructor
  · intro h
    have hc := h []
    have hn := h [.inl ()]
    change s.1.1=t.1.1 at hc
    change s.1.1+s.1.2+s.2=t.1.1+t.1.2+t.2 at hn
    apply Prod.ext
    · exact hc
    · change s.1.2+s.2=t.1.2+t.2
      rw [hc] at hn
      exact add_left_cancel (by simpa only [add_assoc] using hn)
  · intro h w
    have hs := collision_word_factor lam w s
    have ht := collision_word_factor lam w t
    rw [h,←ht] at hs
    have hh := congrArg (fun p : K × K => p.1) hs
    exact hh

theorem collision_strong_injective {Z T : Type} (e : K×K → Z) (f : K → T)
    (hrec : ∀ x y,e x=e y → x.1=y.1)
    (hstep : ∀ s t : CollisionState K,e s.1=e t.1 → f s.2=f t.2 →
      e (collisionStep s).1=e (collisionStep t).1) :
    Function.Injective e ∧ Function.Injective f := by
  constructor
  · intro x y he
    have hc := hrec x y he
    have hn := hrec _ _ (hstep (x,0) (y,0) he rfl)
    change x.1+x.2+0=y.1+y.2+0 at hn
    rw [hc,add_zero,add_zero] at hn
    exact Prod.ext hc (add_left_cancel hn)
  · intro u v he
    have hn := hrec _ _ (hstep ((0,0),u) ((0,0),v) rfl he)
    simpa [collisionStep] using hn

end Nightfall.GSP.Scalar
