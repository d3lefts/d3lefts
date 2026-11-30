import PatternCount
import Theorem2
import ExponentRisk
import QuantumTerminal
import TensorShift

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV12.Wave6 (Primitive Coeff Degree Bounded ambientEval)
open Nightfall.TensorCharacterV12.FiberCount
open Nightfall.StructuralInformation.TensorSymmetricDifferenceXor
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open Nightfall.TensorCharacterV21 (F2 secretSigns)
set_option maxHeartbeats 30000000
noncomputable section

def Ksmall (L Q d : ℕ) : ℕ :=
  52 * (∑ j ∈ range (min L (d-1)+1),L.choose j) *
    ∑ u ∈ Icc 1 d,(d*Q^(2*d-2)).choose u

def Ktilde (L Q d : ℕ) : ℕ :=
  if d≤4 then min (Kbound L Q d) (Ksmall L Q d) else Kbound L Q d

theorem Ksmall_pos (L Q d : ℕ) (hd : 1≤d) (hQ : 1≤Q) : 1≤Ksmall L Q d := by
  have h0 : 0∈range (min L (d-1)+1) := by simp
  have h1 : 1∈Icc 1 d := by simp [hd]
  have ha := Finset.single_le_sum (f := fun j => L.choose j)
    (fun j _ => Nat.zero_le _) h0
  have hb := Finset.single_le_sum (f := fun u => (d*Q^(2*d-2)).choose u)
    (fun u _ => Nat.zero_le _) h1
  simp only [Nat.choose_zero_right] at ha
  simp only [Nat.choose_one_right] at hb
  have hQ' : 0<Q := by omega
  have hd' : 0<d := by omega
  have hprod : 0<d*Q^(2*d-2) := by positivity
  unfold Ksmall
  have hpos : 0<52*(∑ j ∈ range (min L (d-1)+1),L.choose j) *
    ∑ u ∈ Icc 1 d,(d*Q^(2*d-2)).choose u :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  omega

theorem Ktilde_pos (L Q d : ℕ) (hd : 1≤d) (hQ : 1≤Q) : 1≤Ktilde L Q d := by
  unfold Ktilde
  split_ifs
  · exact le_min (le_max_left _ _) (Ksmall_pos L Q d hd hQ)
  · exact le_max_left _ _

/-- All representations are covered by a reference pattern and at most
d-1 additional sites, with at most 2d-2 varying sites in total. -/
theorem anchored_pair_cover {I J A G : Type*} [DecidableEq I]
    [Fintype J] [DecidableEq J] [AddCommGroup G]
    (f : I → J → A) (g : I → G) (h₂ : ∀ x : G,x+x=0)
    (hlocal : ∀ E : Finset I, IsMinimalZeroCircuit g E → (varying f E).card+2≤E.card)
    (hanchor : ∀ E C : Finset I, IsMinimalZeroCircuit g E → C.Nonempty → C⊂E →
      (varying f E \ varying f C).card+C.card+1≤E.card)
    (U B : Finset I) (d : ℕ) (hU : U.card≤d) (hB : B.card≤d)
    (hp : Primitive g U) (hq : Primitive g B)
    (heq : (∑ i ∈ U,g i)=∑ i ∈ B,g i) :
    ∃ P ∈ refPatterns B, ∃ H : Finset J, H.card≤d-1 ∧
      (anchors f P ∪ H).card≤2*d-2 ∧
      (∀ a ∈ U,∃ b ∈ B,∀ j ∉ anchors f P ∪ H,f a j=f b j) := by
  classical
  by_cases hsame : U=B
  · subst U
    exact ⟨∅,(mem_refPatterns B ∅).mpr (by simp [RefPattern]),∅,
      by simp,by simp [anchors],fun a ha => ⟨a,ha,fun _ _ => rfl⟩⟩
  let D := (U \ B) ∪ (B \ U)
  have hz : (∑ i ∈ D,g i)=0 := equal_sums_imply_zero_symmetric_difference h₂ U B g heq
  obtain ⟨P,S,hP,hF,hfree,hsize,hmatch⟩ :=
    anchored_cover_aux f g hlocal hanchor U B D hp hq (Finset.Subset.refl D) hz
  have hne : D.Nonempty := by
    by_contra hn
    apply hsame
    ext i
    constructor
    · intro hi
      by_contra hj
      exact hn ⟨i,Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi,hj⟩))⟩
    · intro hi
      by_contra hj
      exact hn ⟨i,Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hi,hj⟩))⟩
  have hP' : RefPattern B P := ⟨fun C hC =>
    ⟨(hP.1 C hC).1,(hP.1 C hC).2.trans Finset.inter_subset_right⟩,hP.2⟩
  have hDU : (D∩U).card≤U.card := Finset.card_le_card Finset.inter_subset_right
  have hD : D.card≤U.card+B.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card Finset.sdiff_subset))
  rw [if_pos hne] at hfree hsize
  have he : anchors f P ∪ (S \ anchors f P)=S := by
    ext j
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h|⟨h,_⟩)
      · exact hF h
      · exact h
    · intro h
      by_cases hj : j∈anchors f P
      · exact Or.inl hj
      · exact Or.inr ⟨h,hj⟩
  refine ⟨P,(mem_refPatterns B P).mpr hP',S \ anchors f P,by omega,?_,?_⟩
  · rw [he]
    omega
  · rw [he]
    intro a ha
    by_cases hab : a∈B
    · exact ⟨a,hab,fun _ _ => rfl⟩
    · have haD : a∈D := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha,hab⟩))
      obtain ⟨b,hb,h⟩ := hmatch a (Finset.mem_inter.mpr ⟨haD,ha⟩)
      exact ⟨b,(Finset.mem_inter.mp hb).2,h⟩

theorem primitive_fiber_small_abstract {I J A G : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [AddCommGroup G]
    (f : I → J → A) (hf : Function.Injective f) (g : I → G)
    (h₂ : ∀ x : G,x+x=0)
    (hlocal : ∀ E : Finset I, IsMinimalZeroCircuit g E → (varying f E).card+2≤E.card)
    (hanchor : ∀ E C : Finset I, IsMinimalZeroCircuit g E → C.Nonempty → C⊂E →
      (varying f E \ varying f C).card+C.card+1≤E.card)
    (d : ℕ) (hd : 1≤d) (hd4 : d≤4) (hQ : 1≤Fintype.card A) (z : G) :
    (primitiveFiber g d z).card≤Ksmall (Fintype.card J) (Fintype.card A) d := by
  classical
  let F := primitiveFiber g d z
  by_cases hz : z=0
  · have hsub : F⊆({∅} : Finset (Finset I)) := by
      intro U hU
      have hu := (Finset.mem_filter.mp hU).2
      have he : U=∅ := by
        by_contra hn
        exact hu.1 U (Finset.Subset.refl U) (Finset.nonempty_iff_ne_empty.mpr hn) (hu.2.2.trans hz)
      simpa [he]
    exact (Finset.card_le_card hsub).trans (by simpa using Ksmall_pos _ _ d hd hQ)
  by_cases hF : F.Nonempty
  · obtain ⟨B,hBF⟩ := hF
    have hB := (Finset.mem_filter.mp hBF).2
    let N := min (Fintype.card J) (d-1)
    let Hs := (range (N+1)).biUnion (fun j => (univ : Finset J).powersetCard j)
    let Pts := refPatterns B
    let family (P : Finset (Finset I)) (H : Finset J) :=
      if (anchors f P∪H).card≤2*d-2 then
        shortSupports (eligible f B (anchors f P∪H)) d else ∅
    have hcover : F⊆Pts.biUnion (fun P => Hs.biUnion (family P)) := by
      intro U hUF
      have hu := (Finset.mem_filter.mp hUF).2
      obtain ⟨P,hP,H,hH,hS,hm⟩ := anchored_pair_cover f g h₂ hlocal hanchor U B d
        hu.2.1 hB.2.1 hu.1 hB.1 (hu.2.2.trans hB.2.2.symm)
      have hHN : H.card≤N := le_min (by simpa using Finset.card_le_card (Finset.subset_univ H)) hH
      refine Finset.mem_biUnion.mpr ⟨P,hP,Finset.mem_biUnion.mpr ⟨H,?_,?_⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨H.card,Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
      · rw [show family P H=shortSupports (eligible f B (anchors f P∪H)) d by simp [family,hS]]
        have hu0 : 0<U.card := by
          by_contra! hn
          have he : U=∅ := Finset.card_eq_zero.mp (by omega)
          apply hz
          simpa [he] using hu.2.2.symm
        apply Finset.mem_biUnion.mpr
        refine ⟨U.card,Finset.mem_Icc.mpr ⟨by omega,hu.2.1⟩,
          Finset.mem_powersetCard.mpr ⟨?_,rfl⟩⟩
        intro a ha
        obtain ⟨b,hb,h⟩ := hm a ha
        apply Finset.mem_biUnion.mpr
        refine ⟨b,hb,?_⟩
        letI : DecidablePred (fun a : I => ∀ j ∉ anchors f P ∪ H, f a j = f b j) :=
          fun _ => Classical.propDecidable _
        change a ∈ (univ : Finset I).filter (fun a => ∀ j ∉ anchors f P ∪ H, f a j = f b j)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    let C := ∑ u ∈ Icc 1 d,(d*(Fintype.card A)^(2*d-2)).choose u
    have hfamily (P : Finset (Finset I)) (H : Finset J) : (family P H).card≤C := by
      by_cases h : (anchors f P∪H).card≤2*d-2
      · rw [show family P H=shortSupports (eligible f B (anchors f P∪H)) d by simp [family,h]]
        apply shortSupports_card
        apply (eligible_card f hf B (anchors f P∪H) d hB.2.1).trans
        apply Nat.mul_le_mul_left
        have hQr : (1:ℝ)≤Fintype.card A := by exact_mod_cast hQ
        exact_mod_cast (pow_le_pow_right₀ hQr h)
      · simp [family,h]
    have hHs : Hs.card≤∑ j ∈ range (N+1),(Fintype.card J).choose j := by
      calc
        _ ≤ ∑ j ∈ range (N+1),((univ : Finset J).powersetCard j).card := Finset.card_biUnion_le
        _ = _ := by simp [Finset.card_powersetCard]
    have hPts : Pts.card≤52 := refPatterns_card_le B (hB.2.1.trans hd4)
    have hinner (P : Finset (Finset I)) : (Hs.biUnion (family P)).card≤Hs.card*C := by
      calc
        _ ≤ ∑ H ∈ Hs,(family P H).card := Finset.card_biUnion_le
        _ ≤ ∑ _H ∈ Hs,C := Finset.sum_le_sum fun H _ => hfamily P H
        _ = _ := by simp [Nat.mul_comm]
    calc
      F.card ≤ (Pts.biUnion (fun P => Hs.biUnion (family P))).card := Finset.card_le_card hcover
      _ ≤ ∑ P ∈ Pts,(Hs.biUnion (family P)).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ Pts,Hs.card*C := Finset.sum_le_sum fun P _ => hinner P
      _ = Pts.card*(Hs.card*C) := by simp [Nat.mul_comm]
      _ ≤ 52*((∑ j ∈ range (N+1),(Fintype.card J).choose j)*C) :=
        Nat.mul_le_mul hPts (Nat.mul_le_mul_right _ hHs)
      _ = _ := by unfold Ksmall; dsimp [N,C]; ring
  · have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card≤_
    simp [he]

theorem primitive_fiber_small {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j,f i j≠0)
    (hinj : Function.Injective (prefixTensor f L)) (hK : 1≤Fintype.card K)
    (d : ℕ) (hd : 1≤d) (hd4 : d≤4) (z : Coord K L → F2) :
    (primitiveFiber (prefixTensor f L) d z).card≤Ksmall L (Qn K) d := by
  classical
  let A := {a : K → F2 // a≠0}
  let a : I → Fin L → A := fun i j => ⟨f i j.val,hb i j.val⟩
  have ha : Function.Injective a := by
    intro i j he
    apply hinj
    apply (Nightfall.TensorCharacterV12.SourceGeometry.prefix_tensor_unique f hb i j L).mpr
    intro k hk
    exact congrArg Subtype.val (congrFun he ⟨k,hk⟩)
  have h₂ (x : Coord K L → F2) : x+x=0 := by
    funext k
    change x k+x k=0
    generalize x k=y
    fin_cases y <;> decide
  have he (E : Finset I) : varying a E=varying (fun i (j : Fin L) => f i j.val) E := by
    ext j
    simp only [varying,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,k,hk,hne⟩
      exact ⟨i,hi,k,hk,fun h => hne (Subtype.ext h)⟩
    · rintro ⟨i,hi,k,hk,hne⟩
      exact ⟨i,hi,k,hk,fun h => hne (congrArg Subtype.val h)⟩
  have hloc (E : Finset I) (hE : IsMinimalZeroCircuit (prefixTensor f L) E) :
      (varying a E).card+2≤E.card := by
    rw [he]
    exact Nightfall.TensorCharacterV21.actual_circuit_sites f L hb E hE
  have hanch (E C : Finset I) (hE : IsMinimalZeroCircuit (prefixTensor f L) E)
      (hC : C.Nonempty) (hCE : C⊂E) :
      (varying a E \ varying a C).card+C.card+1≤E.card := by
    rw [he,he]
    exact actual_anchored_circuit_sites f L hb E C hE hC hCE
  have hA : Fintype.card A=Qn K := by
    change Fintype.card {a : K → F2 // ¬ a=0}=_
    rw [Fintype.card_subtype_compl (fun a : K → F2 => a=0)]
    simp [Fintype.card_subtype_eq,Fintype.card_fun,ZMod.card,Qn]
  have hQ : 1≤Fintype.card A := by
    rw [hA]
    have h : 2≤2^Fintype.card K := by
      calc
        2=2^1 := by decide
        _≤_ := Nat.pow_le_pow_right (by decide) hK
    unfold Qn
    omega
  simpa only [Fintype.card_fin,hA] using
    primitive_fiber_small_abstract a ha (prefixTensor f L) h₂ hloc hanch d hd hd4 hQ z

theorem primitive_fiber_tilde {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j,f i j≠0)
    (hinj : Function.Injective (prefixTensor f L)) (hK : 1≤Fintype.card K)
    (d : ℕ) (hd : 1≤d) (z : Coord K L → F2) :
    (primitiveFiber (prefixTensor f L) d z).card≤Ktilde L (Qn K) d := by
  unfold Ktilde
  split_ifs with h
  · exact le_min (Nightfall.TensorCharacterV21.primitive_fiber_bound f L hb hinj d z)
      (primitive_fiber_small f L hb hinj hK d hd h z)
  · exact Nightfall.TensorCharacterV21.primitive_fiber_bound f L hb hinj d z

end
end Nightfall.TC21
#print axioms Nightfall.TC21.primitive_fiber_small
#print axioms Nightfall.TC21.primitive_fiber_tilde
