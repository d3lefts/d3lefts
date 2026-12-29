import VolumeII.Questions
import VolumeII.Panel
/-! A local depth obstruction and a strategy checker. All questions in the
protocol are available at every node. Each answer is one bit. -/
namespace VolumeII.Bench
open Finset Questions

variable {I X : Type} {ans : I → X → Bool} {d : ℕ} {s : Finset X}

/-- At the distinguished row, a question eliminates at most one rival.
This bounds the length of that path even in a fully adaptive tree. -/
theorem rivals (tree : Tree ans d s) (x : X) (hx : x ∈ s)
    (F : Finset X) (sub : F ⊆ s) (away : x ∉ F)
    (one : ∀ i, (F.filter fun y => ans i y ≠ ans i x).card ≤ 1) : F.card ≤ d := by
  induction tree generalizing F with
  | done d s h =>
    have lt : F.card < s.card := card_lt_card ⟨sub,fun q => away (q hx)⟩
    omega
  | branch d s i no yes a b =>
    let G := F.filter fun y => ans i y = ans i x
    have fg : G ⊆ F := filter_subset _ _
    have keep : G ⊆ s.filter fun y => ans i y = ans i x := by
      intro y m
      exact mem_filter.mpr ⟨sub (fg m),(mem_filter.mp m).2⟩
    have me : x ∈ s.filter fun y => ans i y = ans i x := mem_filter.mpr ⟨hx,rfl⟩
    have limited (k : I) : (G.filter fun y => ans k y ≠ ans k x).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ fg)).trans (one k)
    have bound : G.card ≤ d := by
      cases e : ans i x
      · rw [e] at keep me
        exact a me G keep (fun g => away (fg g)) limited
      · rw [e] at keep me
        exact b me G keep (fun g => away (fg g)) limited
    have c : G.card + (F.filter fun y => ans i y ≠ ans i x).card = F.card :=
      card_filter_add_card_filter_not (s:=F) (fun y => ans i y = ans i x)
    have := one i
    omega

inductive Plan where
  | leaf (r : ℕ)
  | ask (i : ℕ) (lo hi : Plan)

def recognizes : Plan → ℕ → Bool
  | .leaf r, x => x == r
  | .ask i l h, x => if x.testBit i then recognizes h x else recognizes l x

def legal (w : ℕ) : Plan → ℕ → Bool
  | .leaf _, _ => true
  | .ask _ _ _, 0 => false
  | .ask i l h, d+1 => decide (i < w) && legal w l d && legal w h d

def leaves : Plan → ℕ
  | .leaf _ => 1
  | .ask _ l h => leaves l + leaves h

def bit (w : ℕ) (i : Fin w) (x : ℕ) := x.testBit i.val

theorem strategy {w d : ℕ} {s : Finset ℕ} (p : Plan) (h : legal w p d)
    (ok : ∀ x ∈ s, recognizes p x = true) :
    Tree (bit w) d s ∧ s.card ≤ leaves p := by
  induction p generalizing d s with
  | leaf r =>
    have small : s.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact (beq_iff_eq.mp (ok x hx)).trans (beq_iff_eq.mp (ok y hy)).symm
    exact ⟨Tree.done _ _ small, small⟩
  | ask i l r a b =>
    cases d with
    | zero => simp [legal] at h
    | succ d =>
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
      let q : Fin w := ⟨i,h.1.1⟩
      obtain ⟨t,m⟩ := a (s:=s.filter fun x => bit w q x = false) h.1.2 (by
        intro x mx
        obtain ⟨u,e⟩ := mem_filter.mp mx
        change x.testBit i = false at e
        simpa [recognizes,e] using ok x u)
      obtain ⟨u,n⟩ := b (s:=s.filter fun x => bit w q x = true) h.2 (by
        intro x mx
        obtain ⟨v,e⟩ := mem_filter.mp mx
        change x.testBit i = true at e
        simpa [recognizes,e] using ok x v)
      refine ⟨Tree.branch _ _ q t u,?_⟩
      have c := card_filter_add_card_filter_not (s:=s) (fun x => bit w q x = true)
      simp only [Bool.not_eq_true] at c
      rw [leaves];omega

end VolumeII.Bench
