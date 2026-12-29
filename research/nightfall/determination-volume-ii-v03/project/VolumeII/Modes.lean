import VolumeII.Base
import Mathlib.Data.Fintype.Pi
/-! Signature separation on grouped row coordinates (chapter 24). -/
namespace VolumeII.Modes
open Finset
variable {G I A F : Type} [DecidableEq G] [Fintype G] [Field F]
    (group : I → G) (sign : G → A → F)

def scaled (a : A) (x : I → F) := fun i => sign (group i) a * x i
def piece (g : G) (x : I → F) := fun i => if group i = g then x i else 0

def SpanClosed (W : Set (I → F)) :=
  (0 : I → F) ∈ W ∧ ∀ x ∈ W, ∀ y ∈ W, ∀ a b : F, (fun i => a*x i + b*y i) ∈ W

omit [Fintype G] [DecidableEq G] in
theorem factor (W : Set (I → F)) (cl : SpanClosed W)
    (stable : ∀ x ∈ W, ∀ a, scaled group sign a x ∈ W)
    (x : I → F) (hx : x ∈ W) (a : A) (c d : F) :
    (fun i => ((sign (group i) a - c)/d) * x i) ∈ W := by
  convert cl.2 _ (stable x hx a) _ hx (1/d) (-c/d) using 1
  funext i
  unfold scaled
  ring

theorem projector (separate : Function.Injective sign)
    (W : Set (I → F)) (cl : SpanClosed W)
    (stable : ∀ x ∈ W, ∀ a, scaled group sign a x ∈ W) (x : I → F) (hx : x ∈ W) (g : G) :
    piece group g x ∈ W := by
  have pick (h : G) (ne : h ≠ g) : ∃ a, sign g a ≠ sign h a := by
    by_contra! e
    exact ne (separate (funext e)).symm
  classical
  let sel (h : G) (ne : h ≠ g) := (pick h ne).choose
  let f (h k : G) := if e : h ≠ g then
      (sign k (sel h e) - sign h (sel h e)) / (sign g (sel h e) - sign h (sel h e))
    else 1
  have build (s : Finset G) : (fun i => (∏ h ∈ s, f h (group i)) * x i) ∈ W := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert h s m ih =>
      simp_rw [prod_insert m,mul_assoc]
      by_cases e : h ≠ g
      · simp only [f,dite_eq_left e]
        exact factor group sign W cl stable _ ih _ _ _
      · simpa only [f,dite_eq_right e,one_mul] using ih
  have eq : piece group g x = fun i => (∏ h, f h (group i)) * x i := by
    funext i
    by_cases e : group i = g
    · have one (h : G) : f h g = 1 := by
        unfold f
        split
        next d => exact div_self (sub_ne_zero.mpr (pick _ d).choose_spec)
        next => rfl
      simp [piece,e,one]
    · have zero : f (group i) (group i) = 0 := by simp [f,e]
      rw [prod_eq_zero (f:=fun h => f h (group i)) (mem_univ (group i)) zero,zero_mul]
      simp [piece,e]
  rw [eq]
  exact build _

theorem sum_pieces (x : I → F) (i : I) : ∑ g, piece group g x i = x i := by
  simp [piece]

theorem modes_iff (separate : Function.Injective sign)
    (W : Set (I → F)) (cl : SpanClosed W) :
    (∀ x ∈ W, ∀ a, scaled group sign a x ∈ W) ↔ ∀ x ∈ W, ∀ g, piece group g x ∈ W := by
  refine ⟨projector group sign separate W cl,?_⟩
  intro p x hx a
  have assemble (s : Finset G) : (fun i => ∑ g ∈ s, sign g a * piece group g x i) ∈ W := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty];exact cl.1
    | @insert g s m ih =>
      simpa only [sum_insert m,one_mul] using cl.2 _ (p x hx g) _ ih (sign g a) 1
  have e : scaled group sign a x = (fun i => ∑ g, sign g a * piece group g x i) := by
    funext i
    simp [scaled,piece]
  rw [e]
  exact assemble _

omit [DecidableEq G] in
theorem menu_size {U : Type} [Fintype A] [Fintype U] :
    (∃ code : G → A → U, Function.Injective code) ↔
      Fintype.card G ≤ (Fintype.card U) ^ Fintype.card A := by
  classical
  rw [← Fintype.card_fun]
  exact ⟨fun ⟨_,h⟩ => Fintype.card_le_of_injective _ h,
    fun h => by obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h;exact ⟨e,e.injective⟩⟩
end VolumeII.Modes
