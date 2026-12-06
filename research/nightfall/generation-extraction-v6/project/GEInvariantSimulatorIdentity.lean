import GEActualInvariantSimulator

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6 Nightfall.GEv6.LocalMove
open Nightfall.GEv6.ParallelOptimum
noncomputable section
variable {n : ℕ}

/-- Attach the fixed zero bit whose sign +1 is the no-query sector. -/
def includeIdentity : Word n →ₗ[ZMod 2] Word (n+1) where
  toFun x := Fin.cases 0 x
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' r x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem include_identity_zero (x : Word n) : includeIdentity x 0 = 0 := rfl
theorem include_identity_succ (x : Word n) (i : Fin n) : includeIdentity x i.succ = x i := rfl

theorem include_identity_injective : Function.Injective (includeIdentity (n := n)) := by
  intro x y h
  funext i
  have hi := congrFun h i.succ
  simpa only [include_identity_succ] using hi

def identityWordEmbedding : Word n ↪ Word (n+1) := ⟨includeIdentity,include_identity_injective⟩

def identityCode (C : Submodule (ZMod 2) (Word n)) : Submodule (ZMod 2) (Word (n+1)) :=
  C.map includeIdentity

def identityCodeEquiv (C : Submodule (ZMod 2) (Word n)) : C ≃ₗ[ZMod 2] identityCode C := by
  let f : C →ₗ[ZMod 2] identityCode C :=
    (includeIdentity.comp C.subtype).codRestrict (identityCode C)
      (fun x => Submodule.mem_map.mpr ⟨x.val,x.property,rfl⟩)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    exact include_identity_injective (congrArg Subtype.val h)
  · intro z
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp z.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem identity_code_finrank (C : Submodule (ZMod 2) (Word n)) :
    Module.finrank (ZMod 2) (identityCode C) = Module.finrank (ZMod 2) C :=
  (identityCodeEquiv C).finrank_eq.symm

def identityLaw (p : Word n → ℝ) : Word (n+1) → ℝ := sliceMass includeIdentity p

theorem identity_law_eval (p : Word n → ℝ) (x : Word n) :
    identityLaw p (includeIdentity x) = p x := by
  unfold identityLaw sliceMass
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [show includeIdentity y ≠ includeIdentity x from fun h => hy (include_identity_injective h)]
  · simp

theorem identity_law_zero (p : Word n → ℝ) (y : Word (n+1)) (hy : y 0 ≠ 0) :
    identityLaw p y = 0 := by
  unfold identityLaw sliceMass
  apply Finset.sum_eq_zero
  intro x _
  have h : includeIdentity x ≠ y := by
    intro he
    exact hy ((congrFun he (0 : Fin (n+1))).symm.trans (include_identity_zero x))
  simp [h]

theorem identity_law_invariant (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ)
    (hi : ∀ x (c : C), p (x+c.val)=p x) (y : Word (n+1)) (c : identityCode C) :
    identityLaw p (y+c.val) = identityLaw p y := by
  obtain ⟨z,hz,hcz⟩ := Submodule.mem_map.mp c.property
  change includeIdentity z = c.val at hcz
  rw [← hcz]
  by_cases hy : y 0 = 0
  · let x : Word n := fun i => y i.succ
    have hx : includeIdentity x = y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hy.symm
      · rfl
    rw [← hx,← map_add,identity_law_eval,identity_law_eval]
    exact hi x ⟨z,hz⟩
  · have hy' : (y+includeIdentity z) 0 ≠ 0 := by
      change y 0 + includeIdentity z 0 ≠ 0
      simpa [include_identity_zero] using hy
    rw [identity_law_zero p _ hy',identity_law_zero p y hy]

def identityCosetEmbedding : Finset (Word n) ↪ Finset (Word (n+1)) :=
  ⟨Finset.map identityWordEmbedding,Finset.map_injective _⟩

theorem identity_coset_set (C : Submodule (ZMod 2) (Word n)) (x : Word n) :
    cosetSet (identityCode C) (includeIdentity x) =
      identityCosetEmbedding (cosetSet C x) := by
  ext y
  change y ∈ cosetSet (identityCode C) (includeIdentity x) ↔
    y ∈ (cosetSet C x).map identityWordEmbedding
  constructor
  · intro hy
    have hy' : y-includeIdentity x ∈ identityCode C := by simpa [cosetSet] using hy
    obtain ⟨c,hc,he⟩ := Submodule.mem_map.mp hy'
    have hy'' : includeIdentity (x+c) = y := by
      rw [map_add,he]
      abel
    exact Finset.mem_map.mpr ⟨x+c,by simpa [cosetSet] using hc,hy''⟩
  · intro hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    have hz' : z-x ∈ C := by simpa [cosetSet] using hz
    have hm : includeIdentity z - includeIdentity x ∈ identityCode C :=
      Submodule.mem_map.mpr ⟨z-x,hz',map_sub includeIdentity z x⟩
    simpa [cosetSet,identityWordEmbedding] using hm

theorem identity_coset_law (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ) :
    sliceMass (cosetSet (identityCode C)) (identityLaw p) =
      sliceMass identityCosetEmbedding (sliceMass (cosetSet C) p) := by
  funext K
  have h₁ := Extraction.sum_sliceMass_mul (includeIdentity (n := n)) p
    (fun y => if cosetSet (identityCode C) y = K then (1 : ℝ) else 0)
  have h₂ := Extraction.sum_sliceMass_mul (cosetSet C) p
    (fun S => if identityCosetEmbedding S = K then (1 : ℝ) else 0)
  simp only [identity_coset_set] at h₁
  unfold identityLaw sliceMass at *
  simpa only [mul_ite,mul_one,mul_zero] using h₁.trans h₂.symm

theorem identity_coset_entropy (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ) :
    entropy (sliceMass (cosetSet (identityCode C)) (identityLaw p)) =
      entropy (sliceMass (cosetSet C) p) := by
  rw [identity_coset_law C p]
  exact entropy_of_injective_support identityCosetEmbedding _
    (fun _ _ _ _ he => identityCosetEmbedding.injective he)

end
end Nightfall.GEv6.Mix
