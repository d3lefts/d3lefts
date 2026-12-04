import GEBlockAlgebraDim
import GEWeylCompositional

/-! §8.4 actual local-observable span. The local Pauli basis is proved
on an arbitrary finite coordinate index, then extended by zero to the
physical word. This identifies the existing Weyl-rank calculation
with the span of *all* compressed local matrices. -/
namespace Nightfall.GEv6.ActualLocalSpan
open Finset Classical
open Nightfall.GEv6.LocalMove Nightfall.GEv6.CharacterMarginals
open Nightfall.GEv6.WeylRank
noncomputable section

section Local
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev W (I : Type*) := I → ZMod 2

def dot (u v : W I) : ZMod 2 := ∑ i,u i*v i

def locPauli (u v : W I) : Matrix (W I) (W I) ℂ :=
  fun x y => if x=y+u then sgn (dot v y) else 0

theorem dot_add_left (u v y : W I) : dot (u+v) y = dot u y+dot v y := by
  simp [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem dot_add_right (u v y : W I) : dot u (v+y) = dot u v+dot u y := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem dot_sub_left (u v y : W I) : dot (u-v) y = dot u y-dot v y := by
  simp [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem dot_char_sum (v : W I) :
    ∑ y : W I, sgn (dot v y) = if v=0 then (Fintype.card (W I):ℂ) else 0 := by
  by_cases hv : v=0
  · subst v
    simp [dot,sgn]
  · rw [if_neg hv]
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨i,hi⟩ := hex
    let e : W I := fun j => if j=i then 1 else 0
    have h1 : v i = 1 := by
      rcases zmod2_cases (v i) with h|h
      · exact (hi h).elim
      · exact h
    have he : dot v e = 1 := by
      unfold dot e
      simp [mul_ite,h1]
    have hsum : (∑ y : W I, sgn (dot v y)) = - ∑ y : W I, sgn (dot v y) := by
      calc
        _ = ∑ y : W I, sgn (dot v (y+e)) :=
          (Equiv.sum_comp (Equiv.addRight e) (fun y => sgn (dot v y))).symm
        _ = ∑ y : W I, -sgn (dot v y) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [dot_add_right,he,sgn_add_one]
        _ = _ := by rw [Finset.sum_neg_distrib]
    linear_combination hsum/2

def pairing (A B : Matrix (W I) (W I) ℂ) : ℂ :=
  ∑ p,∑ q, star (A p q)*B p q

def pairingL (A : Matrix (W I) (W I) ℂ) :
    Matrix (W I) (W I) ℂ →ₗ[ℂ] ℂ where
  toFun := pairing A
  map_add' B D := by simp [pairing,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c B := by
    simp only [pairing,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem pairing_pauli (u v a b : W I) :
    pairing (locPauli u v) (locPauli a b) =
      if u=a ∧ v=b then (Fintype.card (W I):ℂ) else 0 := by
  unfold pairing
  rw [Finset.sum_comm]
  have hinner (q : W I) :
      (∑ p : W I,star (locPauli u v p q)*locPauli a b p q) =
        if u=a then sgn (dot (v-b) q) else 0 := by
    rw [Finset.sum_eq_single (q+u)]
    · change star (if q+u=q+u then sgn (dot v q) else 0) *
          (if q+u=q+a then sgn (dot b q) else 0) = _
      rw [if_pos rfl,star_sgn]
      by_cases hua : u=a
      · subst a
        rw [if_pos rfl,if_pos rfl,dot_sub_left,sgn_mul]
      · have hne : q+u ≠ q+a := fun h => hua (add_left_cancel h)
        rw [if_neg hne,if_neg hua,mul_zero]
    · intro p _ hp
      simp [locPauli,hp]
    · simp
  simp_rw [hinner]
  by_cases hua : u=a
  · simp only [if_pos hua]
    rw [dot_char_sum]
    by_cases hvb : v=b
    · simp [hua,hvb]
    · have hne : v-b ≠ 0 := sub_ne_zero.mpr hvb
      simp [hua,hvb,hne]
  · simp [hua]

theorem locPauli_independent :
    LinearIndependent ℂ (fun a : W I × W I => locPauli a.1 a.2) := by
  rw [linearIndependent_iff']
  intro s c hsum a ha
  have h := congrArg (pairingL (locPauli a.1 a.2)) hsum
  rw [map_sum,map_zero] at h
  simp only [map_smul,smul_eq_mul, pairingL, LinearMap.coe_mk, AddHom.coe_mk, pairing_pauli] at h
  rw [Finset.sum_eq_single a] at h
  · rw [if_pos (And.intro rfl rfl)] at h
    have hc : (Fintype.card (W I):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp h).resolve_right hc
  · intro b _ hb
    rw [if_neg (show ¬ (a.1=b.1 ∧ a.2=b.2) from fun h => hb (Prod.ext h.1.symm h.2.symm)),mul_zero]
  · intro hn
    exact absurd ha hn

theorem locPauli_spans :
    Submodule.span ℂ (Set.range (fun a : W I × W I => locPauli a.1 a.2)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card locPauli_independent]
  rw [Fintype.card_prod]
  first
  | exact (Module.finrank_matrix ℂ (W I) (W I)).symm
  | exact (Matrix.finrank_matrix ℂ (W I) (W I)).symm
  | change _ = Module.finrank ℂ (W I → W I → ℂ)
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    push_cast
    <;> ring

end Local

section Physical
variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

def extendMask (S : Finset (Fin n)) (u : S → ZMod 2) : Word n :=
  fun i => if hi : i ∈ S then u ⟨i,hi⟩ else 0

theorem extendMask_support (S : Finset (Fin n)) (u : S → ZMod 2) :
    ∀ i, i ∉ S → extendMask S u i = 0 := by
  intro i hi
  simp [extendMask,hi]

theorem local_pauli_lift (S : Finset (Fin n)) (u v : S → ZMod 2) :
    localOpW S (locPauli u v) = pauliFull (extendMask S u) (extendMask S v) := by
  ext x y
  have hcond : ((∀ i, i ∉ S → x i=y i) ∧
      (fun i : S => x i) = (fun i : S => y i)+u) ↔ x=y+extendMask S u := by
    constructor
    · rintro ⟨hout,hin⟩
      funext i
      by_cases hi : i∈S
      · have h := congrFun hin ⟨i,hi⟩
        simpa [extendMask,hi,Pi.add_apply] using h
      · simp [Pi.add_apply,extendMask,hi,hout i hi]
    · intro h
      refine ⟨?_,?_⟩
      · intro i hi
        simpa [h,Pi.add_apply,extendMask,hi]
      · funext i
        simp [h,Pi.add_apply,extendMask,i.property]
  have hdot : dot v (fun i : S => y i) = ∑ i, extendMask S v i*y i := by
    unfold dot
    rw [← Finset.sum_filter_add_sum_filter_not (s:=univ) (p:=fun i => i∈S)]
    have hz : ∑ i ∈ univ.filter (fun i => i∉S), extendMask S v i*y i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [extendMask,(Finset.mem_filter.mp hi).2]
    rw [hz,add_zero]
    have hf : univ.filter (fun i => i∈S) = S := by ext i; simp
    rw [hf]
    have hu : (univ : Finset S) = S.attach := by ext i; simp
    rw [hu,← Finset.sum_attach S]
    apply Finset.sum_congr rfl
    intro i hi
    simp [extendMask,i.property]
  simp only [localOpW,locPauli,pauliFull,hdot]
  by_cases h : x=y+extendMask S u
  · obtain ⟨h1,h2⟩ := hcond.mpr h
    rw [if_pos h,if_pos h1,if_pos h2]
  · rw [if_neg h]
    by_cases h1 : ∀ i, i ∉ S → x i=y i
    · rw [if_pos h1,if_neg (fun h2 => h (hcond.mp ⟨h1,h2⟩))]
    · rw [if_neg h1]

def restrictMask (S : Finset (Fin n)) (u : Word n) : S → ZMod 2 := fun i => u i

theorem extend_restrict_mask (S : Finset (Fin n)) (u : Word n)
    (h : ∀ i, i ∉ S → u i=0) :
    extendMask S (restrictMask S u)=u := by
  funext i
  by_cases hi : i∈S
  · simp [extendMask,restrictMask,hi]
  · simp [extendMask,hi,h i hi]

def localCompressLinear (S : Finset (Fin n)) :
    Matrix (S → ZMod 2) (S → ZMod 2) ℂ →ₗ[ℂ] Matrix C C ℂ where
  toFun L := compressM C (localOpW S L)
  map_add' L M := by
    ext a b
    simp only [compressM,localOpW,Matrix.add_apply]
    split_ifs <;> simp_all
  map_smul' c L := by
    ext a b
    by_cases h : ∀ i, i∉S → (a:Word n) i=(b:Word n) i <;>
      simp [compressM,localOpW,h,Matrix.smul_apply]

def allLocal (k : ℕ) : Set (Matrix C C ℂ) :=
  {M | ∃ (S : Finset (Fin n)) (L : Matrix (S → ZMod 2) (S → ZMod 2) ℂ),
    S.card ≤ k ∧ M=compressM C (localOpW S L)}

theorem allLocal_span_eq_pauli (k : ℕ) :
    Submodule.span ℂ (allLocal C k) = Submodule.span ℂ (compressedPaulis C k) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨S,L,hS,rfl⟩
    have hmap : Submodule.map (localCompressLinear C S)
        (Submodule.span ℂ (Set.range (fun a : (S → ZMod 2) × (S → ZMod 2) => locPauli a.1 a.2))) ≤
        Submodule.span ℂ (compressedPaulis C k) := by
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro M ⟨_,⟨⟨u,v⟩,rfl⟩,rfl⟩
      change compressM C (localOpW S (locPauli u v)) ∈ _
      rw [local_pauli_lift]
      apply Submodule.subset_span
      exact ⟨S,hS,extendMask S u,extendMask S v,extendMask_support S u,extendMask_support S v,rfl⟩
    apply hmap
    refine ⟨L,?_,rfl⟩
    rw [locPauli_spans]
    trivial
  · apply Submodule.span_le.mpr
    rintro M ⟨S,hS,u,v,hu,hv,rfl⟩
    apply Submodule.subset_span
    refine ⟨S,locPauli (restrictMask S u) (restrictMask S v),hS,?_⟩
    rw [local_pauli_lift,extend_restrict_mask S u hu,extend_restrict_mask S v hv]

theorem actual_local_rank (k : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ (allLocal C k)) =
      Fintype.card {a // Admissible C k a} := by
  rw [allLocal_span_eq_pauli,finrank_compressedPaulis]

theorem actual_composition_rank (k t : ℕ) :
    Module.finrank ℂ ↥((Submodule.span ℂ (allLocal C k))^t : Submodule ℂ (Matrix C C ℂ)) =
      (sumset C k t).card := by
  rw [allLocal_span_eq_pauli,finrank_pow_span]

end Physical
end
end Nightfall.GEv6.ActualLocalSpan
