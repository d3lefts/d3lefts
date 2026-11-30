import TC31Kernel
import TC31Average
import TC31Quantum

namespace Nightfall.TC31
open Finset
open Nightfall.TensorCharacterV21 (Binary binary_cases)
open Nightfall.TensorCharacterV12.Wave6
noncomputable section
set_option maxHeartbeats 30000000

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- The actual linear map from indexed support coordinates to the ambient
binary row space. -/
def supportMap (a : I → P → Binary) (S : Finset I) : (S → Binary) →ₗ[Binary] (P → Binary) where
  toFun v := ∑ i : S,v i • a i.val
  map_add' x y := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r x := by
    rcases binary_cases r with hr | hr
    · rw [hr]; simp
    · rw [hr]; simp

def supportExtend (S : Finset I) (v : S → Binary) : I → Binary :=
  fun i => if h : i∈S then v ⟨i,h⟩ else 0

theorem supportExtend_sum (a : I → P → Binary) (S : Finset I) (v : S → Binary) :
    (∑ i,supportExtend S v i • a i)=supportMap a S v := by
  classical
  change (∑ i,supportExtend S v i • a i)=∑ i : S,v i • a i.val
  rw [Finset.sum_coe_sort]
  apply (Finset.sum_subset (Finset.subset_univ S)
    (fun i _ hi => by simp [supportExtend,hi])).symm.trans
  apply Finset.sum_congr rfl
  intro i hi
  simp [supportExtend,hi]

def supportKerEquiv (a : I → P → Binary) (S : Finset I) :
    (supportMap a S).ker ≃ₗ[Binary] supportedKer a S where
  toFun v := ⟨supportExtend S v.val,by
    change (∀ i∉S,supportExtend S v.val i=0) ∧
      (∑ i,supportExtend S v.val i • a i)=0
    exact ⟨fun i hi => by simp [supportExtend,hi],
      (supportExtend_sum a S v.val).trans v.property⟩⟩
  invFun w := ⟨fun i => w.val i.val,by
    have hw := w.property
    change (∀ i∉S,w.val i=0) ∧ (∑ i,w.val i • a i)=0 at hw
    have he : supportExtend S (fun i => w.val i.val)=w.val := by
      funext i
      by_cases hi : i∈S <;> simp [supportExtend,hi,hw.1 i]
    change supportMap a S (fun i => w.val i.val)=0
    rw [← supportExtend_sum,he,hw.2]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    simp [supportExtend,i.property]
  right_inv w := by
    apply Subtype.ext
    funext i
    have hw := w.property
    change (∀ i∉S,w.val i=0) ∧ (∑ i,w.val i • a i)=0 at hw
    by_cases hi : i∈S <;> simp [supportExtend,hi,hw.1 i]
  map_add' v w := by
    apply Subtype.ext
    funext i
    by_cases hi : i∈S <;> simp [supportExtend,hi]
  map_smul' r v := by
    apply Subtype.ext
    funext i
    by_cases hi : i∈S <;> simp [supportExtend,hi]

theorem supportMap_range (a : I → P → Binary) (S : Finset I) :
    (supportMap a S).range=Submodule.span Binary (Set.range (fun i : S => a i.val)) := by
  classical
  apply le_antisymm
  · rintro y ⟨v,rfl⟩
    change (∑ i : S,v i • a i.val) ∈ _
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro y ⟨i,rfl⟩
    refine ⟨fun j => if j=i then 1 else 0,?_⟩
    change (∑ j : S,(if j=i then 1 else 0) • a j.val)=a i.val
    simp

theorem nullity_rank_identity (a : I → P → Binary) (S : Finset I) :
    nullity a S + Module.finrank Binary
      (Submodule.span Binary (Set.range (fun i : S => a i.val)))=S.card := by
  have he := (supportKerEquiv a S).finrank_eq
  have hr := LinearMap.finrank_range_add_finrank_ker (supportMap a S)
  rw [supportMap_range,he,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hr
  unfold nullity
  omega

theorem primitive_small (a : I → P → Binary) (hn : ∀ i,a i≠0)
    (hi : Function.Injective a) (S : Finset I) (hS : S.card≤2) :
    Primitive a S := by
  classical
  intro C hC hne hz
  have hc := (Finset.card_le_card hC).trans hS
  have hcpos := Finset.card_pos.mpr hne
  have hcases : C.card=1 ∨ C.card=2 := by omega
  rcases hcases with h|h
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    exact hn i (by simpa using hz)
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h
    have he : a i+a j=0 := by simpa [hij] using hz
    have hh : a i=a j := by
      funext k
      have h := congrFun he k
      change a i k+a j k=0 at h
      rcases binary_cases (a i k) with h0|h1 <;>
        rcases binary_cases (a j k) with h2|h3 <;> simp_all
    exact hij (hi hh)

theorem small_degree_projection_identity (a : I → P → Binary) (hn : ∀ i,a i≠0)
    (hi : Function.Injective a) (d : ℕ) (hd : d≤2) (p : Coeff I) (hp : Degree p d) :
    filterProjection a d p=p := by
  apply projection_fixed
  intro S hs
  apply hp S
  by_contra! h
  exact hs (primitive_small a hn hi S (h.trans hd))

/-- Probability mass and support invariants for the descending stages. -/
def ConvexRetained (a : I → P → Binary) (S : Finset I) (p : Coeff I) : Prop :=
  (∀ T,0≤p T) ∧ (∑ T,p T)=1 ∧ (∀ T,T∉retained a S → p T=0)

theorem retained_trans (a : I → P → Binary) (S U T : Finset I)
    (hU : U∈retained a S) (hT : T∈retained a U) : T∈retained a S := by
  obtain ⟨hUs,hUf⟩ := (mem_retained a S U).mp hU
  obtain ⟨hTs,hTf⟩ := (mem_retained a U T).mp hT
  exact (mem_retained a S T).mpr ⟨hTs.trans hUs,hTf.trans hUf⟩

theorem stage_convex (a : I → P → Binary) (S : Finset I) (j : ℕ)
    (p : Coeff I) (hp : ConvexRetained a S p) (hl : InLayer (nullity a) (j+1) p) :
    ConvexRetained a S (stage a (j+1) p) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro T
    change 0≤∑ U : Finset I,p U*stepWeight a (j+1) U T
    apply Finset.sum_nonneg
    intro U _
    by_cases h : j+1<nullity a U
    · rw [hl U h,zero_mul]
    · apply mul_nonneg (hp.1 U)
      apply step_nonnegative a (j+1) (by omega)
      rw [nullity_count]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · change (∑ T : Finset I,∑ U : Finset I,p U*stepWeight a (j+1) U T)=1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,step_row_sum,mul_one]
    exact hp.2.1
  · intro T hT
    change (∑ U : Finset I,p U*stepWeight a (j+1) U T)=0
    apply Finset.sum_eq_zero
    intro U _
    by_cases hU : U∈retained a S
    · have hn : T∉retained a U := fun h => hT (retained_trans a S U T hU h)
      rw [step_outside a _ _ _ hn,mul_zero]
    · rw [hp.2.2 U hU,zero_mul]

theorem projection_convex (a : I → P → Binary) (S : Finset I) (j : ℕ)
    (p : Coeff I) (hp : ConvexRetained a S p) (hl : InLayer (nullity a) j p) :
    ConvexRetained a S (filterProjection a j p) := by
  induction j generalizing p with
  | zero => simpa [filterProjection] using hp
  | succ j ih =>
    change ConvexRetained a S (filterProjection a j (stage a (j+1) p))
    exact ih _ (stage_convex a S j p hp hl)
      (stage_descends a (nullity a) (nullity_count a) (actual_nullity_drop a) j p hl)

def monoCoeff (S : Finset I) : Coeff I := fun T => if T=S then 1 else 0

theorem projected_monomial_convex (a : I → P → Binary) (d : ℕ) (S : Finset I)
    (hS : S.card≤d) :
    ConvexRetained a S (filterProjection a d (monoCoeff S)) ∧
      PrimitiveCoeffs a (filterProjection a d (monoCoeff S)) := by
  classical
  have hd : Degree (monoCoeff S) d := by
    intro T hT
    have hne : T≠S := by
      intro h
      subst T
      omega
    simp [monoCoeff,hne]
  refine ⟨projection_convex a S d _ ?_ ?_,actual_projection_primitive a d _ hd⟩
  · refine ⟨fun T => by unfold monoCoeff; split_ifs <;> positivity,by simp [monoCoeff],?_⟩
    intro T hT
    have hne : T≠S := fun h => hT (h.symm ▸ self_retained a S)
    simp [monoCoeff,hne]
  · intro T hT
    exact hd T (lt_of_lt_of_le hT (nullity_le_card a T))

end
end Nightfall.TC31
#print axioms Nightfall.TC31.nullity_rank_identity
#print axioms Nightfall.TC31.small_degree_projection_identity
#print axioms Nightfall.TC31.projected_monomial_convex
