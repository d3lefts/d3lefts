import GSPAffineInformation
import GSPFano
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Nightfall.GSP.StaticCode
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
noncomputable section

abbrev F := ZMod 2
variable {I : Type} [Fintype I] [DecidableEq I]

def codeMass (C : Submodule F (I→F)) [Fintype C] : (I→F)→ℝ :=
  sliceMass (fun x : C=>x.val) (uniform C)

theorem codeMass_support (C : Submodule F (I→F)) [Fintype C] (x : I→F) :
    (∀ hx : x∈C,codeMass C x=uniform C ⟨x,hx⟩) ∧
      (x∉C → codeMass C x=0) := by
  classical
  unfold codeMass sliceMass
  constructor
  · intro hx
    rw [Finset.sum_eq_single (⟨x,hx⟩ : C)]
    · simp
    · intro y _ hy
      have hne : y.val≠x := fun h=>hy (Subtype.ext h)
      simp [hne]
    · simp
  · intro hx
    apply Finset.sum_eq_zero
    intro y _
    have hne : y.val≠x := fun h=>hx (h ▸ y.property)
    simp [hne]

theorem codeMass_positive (C : Submodule F (I→F)) [Fintype C] (x : I→F) :
    0<codeMass C x ↔ x∈C := by
  classical
  by_cases hx : x∈C
  · rw [(codeMass_support C x).1 hx]
    simp only [hx,iff_true]
    unfold uniform
    positivity
  · rw [(codeMass_support C x).2 hx]
    simp [hx]

theorem codeMass_entropy (C : Submodule F (I→F)) [Fintype C] :
    entropy (codeMass C)=Real.log (Fintype.card C) := by
  classical
  let v : C→(I→F) := Subtype.val
  have h := entropy_coarsening v (uniform C) (uniform_nonnegative C)
  have hrow (x : I→F) :
      sliceMass v (uniform C) x*entropy (conditionalMass v (uniform C) x)=0 := by
    by_cases hm : sliceMass v (uniform C) x=0
    · simp [hm]
    · have hp : 0<codeMass C x :=
        lt_of_le_of_ne (slice_nonneg v (uniform C) (uniform_nonnegative C) x) (Ne.symm hm)
      have hx := (codeMass_positive C x).mp hp
      have he := entropy_concentrated (conditionalMass v (uniform C) x) (⟨x,hx⟩ : C)
        (conditional_nonneg v (uniform C) (uniform_nonnegative C) x)
        (conditional_total v (uniform C) x hm)
        (by
          intro y hy
          have hv : v y≠x := fun he=>hy (Subtype.ext he)
          simp [conditionalMass,hv])
      rw [he,mul_zero]
  simp_rw [hrow] at h
  simpa [v,codeMass,uniform_entropy] using h.symm

def weight (x : I→F) : ℕ := (Finset.univ.filter fun i=>x i≠0).card

def MinimumDistance (C : Submodule F (I→F)) (d : ℕ) : Prop :=
  ∀ x∈C,x≠0 → d≤weight x

/-- Uniform binary linear codes of minimum distance at least two have
singleton positive product components. The Wyner cost is exactly the
code dimension in bits, not the ambient number of coordinates. -/
theorem code_wyner_dimension (C : Submodule F (I→F)) [Fintype C]
    (hC : MinimumDistance C 2) :
    wyner (X:=fun _ : I=>F) (codeMass C)/Real.log 2=Module.finrank F C := by
  classical
  have hn := slice_nonneg (fun x : C=>x.val) (uniform C) (uniform_nonnegative C)
  have ht : ∑ x,codeMass C x=1 :=
    (slice_mass_total _ _).trans (uniform_total C)
  have h := rectangle_singleton_sufficient (X:=fun _ : I=>F) (codeMass C) hn ht
    (by
      intro x y hx hy hm
      obtain ⟨i,hi⟩ := hm
      by_contra hne
      have hxy : x-y∈C := C.sub_mem ((codeMass_positive C x).mp hx) ((codeMass_positive C y).mp hy)
      have hd := hC (x-y) hxy (sub_ne_zero.mpr hne)
      have hs : (Finset.univ.filter fun j=>(x-y) j≠0)⊆({i} : Finset I) := by
        intro j hj
        by_contra hji
        have hnot : j≠i := by simpa using hji
        have hzero : (x-y) j=0 := by simp [hi j hnot]
        exact (Finset.mem_filter.mp hj).2 hzero
      have hc := Finset.card_le_card hs
      simp only [Finset.card_singleton] at hc
      unfold weight at hd
      omega)
  rw [h,codeMass_entropy]
  let e := (Module.finBasis F C).equivFun
  have hc : Fintype.card C=2^Module.finrank F C := by
    rw [Fintype.card_congr e.toEquiv,Fintype.card_fun,Fintype.card_fin]
    rfl
  rw [hc,Nat.cast_pow,Real.log_pow]
  have hlog : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog] <;> norm_num

/-- Dual support is counted by the coefficients on the actual
coordinate basis. The dual-distance hypothesis is exactly that every
nonzero annihilating row has at least d nonzero coordinates. -/
def DualDistance (C : Submodule F (I→F)) (d : ℕ) : Prop :=
  ∀ f : (I→F)→ₗ[F] F, f≠0 → (∀ x∈C,f x=0) →
    d≤(Finset.univ.filter fun i=>f (Pi.single i 1)≠0).card

def select {J : Type} (q : J→I) : (I→F)→ₗ[F] (J→F) where
  toFun x j := x (q j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem select_surjective {J : Type} (q : J→I) (hq : Function.Injective q) :
    Function.Surjective (select q) := by
  intro v
  refine ⟨Function.extend q v (fun _=>0),?_⟩
  funext j
  exact hq.extend_apply v (fun _=>0) j

/-- Any projection of fewer than d-dual distinct coordinates is
surjective, proved by extending a nonzero annihilator of a deficient
projection to the ambient code dual. -/
theorem short_projection_surjective (C : Submodule F (I→F))
    (d : ℕ) (hd : DualDistance C d) {J : Type} [Fintype J]
    (q : J→I) (hq : Function.Injective q) (ht : Fintype.card J<d) :
    Function.Surjective ((select q).comp C.subtype) := by
  classical
  let B := (select q).comp C.subtype
  by_contra h
  have hproper : LinearMap.range B<⊤ :=
    lt_top_iff_ne_top.mpr (fun he=>h (LinearMap.range_eq_top.mp he))
  obtain ⟨g,hg,hvan⟩ := (LinearMap.range B).exists_le_ker_of_lt_top hproper
  let f := g.comp (select q)
  have hf : f≠0 := by
    intro h0
    apply hg
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := select_surjective q hq v
    exact DFunLike.congr_fun h0 x
  have hC : ∀ x∈C,f x=0 := by
    intro x hx
    have he := hvan (show B (⟨x,hx⟩ : C)∈LinearMap.range B from ⟨⟨x,hx⟩,rfl⟩)
    exact he
  have hs : (Finset.univ.filter fun i=>f (Pi.single i 1)≠0)⊆(Finset.univ.image q) := by
    intro i hi
    by_contra hn
    have hq' : ∀ j,q j≠i := fun j he=>hn (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,he⟩)
    have hz : select q (Pi.single i 1)=0 := by
      funext j
      change (Pi.single i (1:F) : I→F) (q j)=0
      simp [Pi.single_apply,hq' j]
    exact (Finset.mem_filter.mp hi).2 (by change g (select q (Pi.single i 1))=0; rw [hz,map_zero])
  have hh := (hd f hf hC).trans ((Finset.card_le_card hs).trans (Finset.card_image_le))
  simp only [Finset.card_univ] at hh
  omega

theorem short_projection_uniform (C : Submodule F (I→F)) [Fintype C]
    (d : ℕ) (hd : DualDistance C d) {J : Type} [Fintype J] [DecidableEq J]
    (q : J→I) (hq : Function.Injective q) (ht : Fintype.card J<d) :
    sliceMass ((select q).comp C.subtype) (uniform C)=uniform (J→F) :=
  uniform_linear_image _ (short_projection_surjective C d hd q hq ht)

/-- Actual deterministic adaptive distinct-coordinate transcripts:
the query at each position is a function only of the preceding
answers. Fixing a complete transcript fixes a distinct set of
coordinates. This is the exact law for any such causal trace, not an
independence assumption about adaptively chosen locations. -/
theorem adaptive_short_transcripts (C : Submodule F (I→F)) [Fintype C]
    (d t : ℕ) (hd : DualDistance C d) (ht : t<d)
    (q : Fin t→(Fin t→F)→I)
    (causal : ∀ j a b,(∀ k : Fin t,k.val<j.val → a k=b k) → q j a=q j b)
    (distinct : ∀ a,Function.Injective (fun j=>q j a))
    (trace : C→Fin t→F)
    (actual : ∀ x j,trace x j=x.val (q j (trace x))) :
    sliceMass trace (uniform C)=uniform (Fin t→F) := by
  classical
  funext a
  let B := (select (fun j=>q j a)).comp C.subtype
  have he (x : C) : trace x=a ↔ B x=a := by
    constructor
    · intro hx
      funext j
      change x.val (q j a)=a j
      simpa [hx] using (actual x j).symm
    · intro hx
      funext j
      have h : ∀ m : ℕ,∀ j : Fin t,j.val=m → trace x j=a j := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro j hj
          have hq : q j (trace x)=q j a :=
            causal j _ _ (fun k hk=>ih k.val (by omega) k rfl)
          rw [actual,hq]
          exact congrFun hx j
      exact h j.val j rfl
  have hmass : sliceMass trace (uniform C) a=sliceMass B (uniform C) a := by
    unfold sliceMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : trace x=a
    · simp [hx,(he x).mp hx]
    · have hb : B x≠a := fun h=>hx ((he x).mpr h)
      simp [hx,hb]
  rw [hmass]
  exact congrFun (short_projection_uniform C d hd (fun j=>q j a) (distinct a) (by simpa using ht)) a

end
end Nightfall.GSP.StaticCode
