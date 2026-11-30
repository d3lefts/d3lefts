import TC31Bell
import TC31SharpFiber
import SmallFiber

namespace Nightfall.TC31
open Finset
open Nightfall.TC21
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV12.Wave6 (Primitive)
open Nightfall.TensorCharacterV12.FiberCount
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open Nightfall.TensorCharacterV21 (F2)
noncomputable section
set_option maxHeartbeats 30000000

def B31 (L Q d : ℕ) : ℕ :=
  bell (d+1) * (∑ j ∈ range (min L (d-1)+1), L.choose j) *
    ∑ u ∈ range (d+1), (d*Q^(2*d-2)).choose u

theorem B31_pos (L Q d : ℕ) : 1 ≤ B31 L Q d := by
  have ha := Finset.single_le_sum (f := fun j => L.choose j)
    (fun j _ => Nat.zero_le _) (show 0 ∈ range (min L (d-1)+1) by simp)
  have hb := Finset.single_le_sum (f := fun u => (d*Q^(2*d-2)).choose u)
    (fun u _ => Nat.zero_le _) (show 0 ∈ range (d+1) by simp)
  simp only [Nat.choose_zero_right] at ha hb
  unfold B31
  calc
    1 = 1*1*1 := by decide
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (bell_pos _ (by omega)) ha) hb

theorem primitive_fiber_sharp_abstract {I J A G : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [AddCommGroup G]
    (f : I → J → A) (hf : Function.Injective f) (g : I → G)
    (h₂ : ∀ x : G,x+x=0)
    (hlocal : ∀ E : Finset I, IsMinimalZeroCircuit g E → (varying f E).card+2≤E.card)
    (hanchor : ∀ E C : Finset I, IsMinimalZeroCircuit g E → C.Nonempty → C⊂E →
      (varying f E \\ varying f C).card+C.card+1≤E.card)
    (d : ℕ) (hd : 1≤d) (hQ : 1≤Fintype.card A) (z : G) :
    (primitiveFiber g d z).card≤B31 (Fintype.card J) (Fintype.card A) d := by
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
    exact (Finset.card_le_card hsub).trans (by simpa using B31_pos _ _ d)
  by_cases hF : F.Nonempty
  · obtain ⟨B,hBF⟩ := hF
    have hB := (Finset.mem_filter.mp hBF).2
    have hcover : ∀ U ∈ F, ∃ P ∈ refPatterns B, ∃ H : Finset J,
        H.card≤d-1 ∧ (anchors f P ∪ H).card≤2*d-2 ∧
        U.card≤d ∧ U⊆eligible f B (anchors f P ∪ H) := by
      intro U hUF
      have hu := (Finset.mem_filter.mp hUF).2
      obtain ⟨P,hP,H,hH,hS,hm⟩ := anchored_pair_cover f g h₂ hlocal hanchor U B d
        hu.2.1 hB.2.1 hu.1 hB.1 (hu.2.2.trans hB.2.2.symm)
      refine ⟨P,hP,H,hH,hS,hu.2.1,?_⟩
      intro a ha
      obtain ⟨b,hb,h⟩ := hm a ha
      apply Finset.mem_biUnion.mpr
      refine ⟨b,hb,?_⟩
      letI : DecidablePred (fun a : I => ∀ j ∉ anchors f P ∪ H, f a j = f b j) :=
        fun _ => Classical.propDecidable _
      change a ∈ (univ : Finset I).filter (fun a => ∀ j ∉ anchors f P ∪ H, f a j = f b j)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    apply (sharp_cover_count f hf B d hB.2.1 hQ (refPatterns B) (anchors f) F hcover).trans
    unfold B31
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (refPatterns_card_bell B d hB.2.1))
  · have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card≤_
    simp [he]

theorem primitive_fiber_sharp {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ) (hb : ∀ i j,f i j≠0)
    (hinj : Function.Injective (prefixTensor f L)) (hK : 1≤Fintype.card K)
    (d : ℕ) (hd : 1≤d) (z : Coord K L → F2) :
    (primitiveFiber (prefixTensor f L) d z).card≤B31 L (Qn K) d := by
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
    primitive_fiber_sharp_abstract a ha (prefixTensor f L) h₂ hloc hanch d hd hQ z



theorem B31_poly (Q d : ℕ) (hd : 1≤d) :
    ∃ C : ℝ,0≤C ∧ ∀ L : ℕ,1≤L → (B31 L Q d:ℝ)≤C*(L:ℝ)^(d-1) := by
  let S := ∑ u ∈ range (d+1),(d*Q^(2*d-2)).choose u
  refine ⟨(bell (d+1)*d*S:ℕ),by positivity,?_⟩
  intro L hL
  have hLr : (1:ℝ)≤L := by exact_mod_cast hL
  have hs : (∑ j ∈ range (min L (d-1)+1),L.choose j) ≤ d*L^(d-1) := by
    calc
      _ ≤ ∑ _j ∈ range (min L (d-1)+1),L^(d-1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j≤d-1 := by have := Finset.mem_range.mp hj; omega
        calc
          _ ≤ L^j := Nat.choose_le_pow _ _
          _ ≤ _ := by exact_mod_cast (pow_le_pow_right₀ hLr hj')
      _ = (min L (d-1)+1)*L^(d-1) := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := min_le_right L (d-1); omega)
  have h : B31 L Q d≤(bell (d+1)*d*S)*L^(d-1) := by
    unfold B31
    change bell (d+1)*(∑ j ∈ range (min L (d-1)+1),L.choose j)*S≤_
    calc
      _ ≤ bell (d+1)*(d*L^(d-1))*S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = _ := by ring
  exact_mod_cast h

end
end Nightfall.TC31
#print axioms Nightfall.TC31.primitive_fiber_sharp
#print axioms Nightfall.TC31.B31_poly
