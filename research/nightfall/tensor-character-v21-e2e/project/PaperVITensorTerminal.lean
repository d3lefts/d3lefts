import SynthesisTensorDistance

/-! Paper VI tensor-code specialization on the actual recursive row source.
The uniform observed law is the image of ALL linear functionals, with
no supplied cardinality, minimum distance, or entropy hypothesis. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Nightfall.StructuralInformation.PaperVITensorTerminal
open Finset
open Nightfall.StructuralInformation.SubcubeAllSpacesL3
open Nightfall.StructuralInformation.SubcubeAllLevels
open Nightfall.StructuralInformation.SubcubeSharpness
open Nightfall.StructuralInformation.SynthesisTensorDistance

abbrev Row (n : ℕ) := {a : E n // a ∈ R n}
abbrev Dual (n : ℕ) := E n →ₗ[K] K

noncomputable def dualEquiv (n : ℕ) :
    (Fin (Module.finrank K (E n)) → K) ≃ Dual n :=
  ((Module.finBasis K (E n)).constr K).toEquiv

noncomputable local instance dualFintype (n : ℕ) : Fintype (Dual n) :=
  Fintype.ofEquiv _ (dualEquiv n)

theorem dual_card (n : ℕ) : Fintype.card (Dual n) = 2^(2^n) := by
  rw [← Fintype.card_congr (dualEquiv n), Fintype.card_fun,
    Fintype.card_fin, ZMod.card, finrank_E]

def bit (x : K) : Bool := decide (x ≠ 0)

theorem bit_injective : Function.Injective bit := by
  intro x y h
  fin_cases x <;> fin_cases y
  all_goals first | rfl | (exfalso; revert h; decide)

def evaluate (n : ℕ) (s : Dual n) : Row n → Bool :=
  fun a => bit (s a.1)

theorem row_card (n : ℕ) : Fintype.card (Row n) = 3^n := by
  rw [Fintype.card_coe, all_levels_cardinality]

theorem weight_is_distance (n : ℕ) (s t : Dual n) :
    (univ.filter fun a : Row n => evaluate n s a ≠ evaluate n t a).card =
      weight (R n) (s-t) := by
  classical
  let f : Row n ↪ E n := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (univ.filter fun a : Row n => evaluate n s a ≠ evaluate n t a).map f =
      (R n).filter fun a => (s-t) a ≠ 0 := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, f,
      Function.Embedding.coeFn_mk, LinearMap.sub_apply, sub_ne_zero]
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨u.2,?_⟩
      intro h
      apply hu
      simp [evaluate,h]
    · rintro ⟨ha,h⟩
      refine ⟨⟨a,ha⟩,?_,rfl⟩
      intro he
      exact h (bit_injective he)
  unfold weight
  rw [← hmap,Finset.card_map]

theorem evaluate_injective (n : ℕ) : Function.Injective (evaluate n) := by
  intro s t h
  by_contra hn
  have hd := distance_lower n (s-t) (sub_ne_zero.mpr hn)
  rw [← weight_is_distance n s t,h] at hd
  simp at hd

noncomputable def code (n : ℕ) : Finset (Row n → Bool) := by
  classical
  exact univ.map ⟨evaluate n,evaluate_injective n⟩

theorem code_card (n : ℕ) : (code n).card = 2^(2^n) := by
  classical
  rw [code,Finset.card_map,Finset.card_univ,dual_card]

theorem code_nonempty (n : ℕ) : (code n).Nonempty := by
  apply Finset.card_pos.mp
  rw [code_card]
  positivity

theorem code_mem (n : ℕ) (x : Row n → Bool) :
    x ∈ code n ↔ ∃ s : Dual n, evaluate n s = x := by
  classical
  simp [code]

theorem code_distance (n : ℕ) (x y : Row n → Bool)
    (hx : x ∈ code n) (hy : y ∈ code n) (hne : x ≠ y) :
    2^n ≤ (univ.filter fun a => x a ≠ y a).card := by
  obtain ⟨s,rfl⟩ := (code_mem n x).mp hx
  obtain ⟨t,rfl⟩ := (code_mem n y).mp hy
  rw [weight_is_distance]
  exact distance_lower n (s-t) (sub_ne_zero.mpr (fun h => hne (congrArg (evaluate n) h)))

theorem code_exact_parameters (n : ℕ) :
    (Fintype.card (Row n) = 3^n) ∧ (code n).card = 2^(2^n) ∧
    (∀ x ∈ code n, ∀ y ∈ code n, x ≠ y →
      2^n ≤ (univ.filter fun a => x a ≠ y a).card) ∧
    (∃ x ∈ code n, ∃ y ∈ code n, x ≠ y ∧
      (univ.filter fun a => x a ≠ y a).card = 2^n) := by
  refine ⟨row_card n,code_card n,fun x hx y hy h => code_distance n x y hx hy h,?_⟩
  have hw := distance_witness n
  have hn : witness n ≠ 0 := by
    intro h
    rw [h,weight_zero] at hw
    exact (Nat.ne_of_gt (by positivity : 0 < 2^n)) hw.symm
  refine ⟨evaluate n (witness n), (code_mem _ _).mpr ⟨_,rfl⟩,
    evaluate n 0, (code_mem _ _).mpr ⟨_,rfl⟩,?_ ,?_⟩
  · exact fun h => hn (evaluate_injective n h)
  · rw [weight_is_distance,sub_zero,hw]


end Nightfall.StructuralInformation.PaperVITensorTerminal
#print axioms Nightfall.StructuralInformation.PaperVITensorTerminal.code_exact_parameters
