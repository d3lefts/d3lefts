import VolumeII.Evidence
import VolumeII.Control

/-! Volume II, pp. 30 and 39. The evidence problem permits empty residual
supports. The finite control problem uses exactly the win recursion. -/
namespace VolumeII.Evidence
open Finset
open scoped Classical

/-- J and C are the changed exceptional and ordinary components. -/
def joint_survival (I X V : Type) (A : I → Finset X) (D : I → Finset V)
    (s : Finset I) (k : ℕ) : Prop :=
  ∀ (J : Finset X) (C : Finset V), J.card + C.card ≤ k →
    ∃ i ∈ s, Disjoint J (A i) ∧ Disjoint C (D i)

theorem residual_selection (I X V : Type) [Fintype I]
    (A : I → Finset X) (D : I → Finset V)
    (T : TreeSupports (fun i : {i : I // (D i).Nonempty} => D i.val))
    (s : Finset I) (k : ℕ) (robust : joint_survival I X V A D s k)
    (J : Finset X) (budget : J.card ≤ k) :
    ∃ p ⊆ s, p.card ≤ k - J.card + 1 ∧
      ∀ C : Finset V, C.card ≤ k - J.card →
        ∃ i ∈ p, Disjoint J (A i) ∧ Disjoint C (D i) := by
  classical
  by_cases empty : ∃ i ∈ s, Disjoint J (A i) ∧ D i = ∅
  · obtain ⟨i,hi,hj,h⟩ := empty
    exact ⟨{i},singleton_subset_iff.mpr hi,by simp,
      fun C _ => ⟨i,mem_singleton_self _,hj,by simp [h]⟩⟩
  let R := {i : I // (D i).Nonempty}
  let residual : R → Finset V := fun i => D i.val
  let available : Finset R :=
    univ.filter fun i : R => i.val ∈ s ∧ Disjoint J (A i.val)
  have good : Survives residual available (k - J.card) := by
    intro C size
    obtain ⟨i,hi,hj,hc⟩ := robust J C (by omega)
    have pos : (D i).Nonempty := by
      by_contra neg
      exact empty ⟨i,hi,hj,not_nonempty_iff_eq_empty.mp neg⟩
    exact ⟨⟨i,pos⟩,mem_filter.mpr ⟨mem_univ _,hi,hj⟩,hc⟩
  obtain ⟨p,sub,dis,big⟩ := (tree_test T available (k - J.card)).mp good
  obtain ⟨q,qp,size⟩ := exists_subset_card_eq (show k - J.card + 1 ≤ p.card from big)
  have packed : Packed residual q :=
    fun i a j b v c d => dis i (qp a) j (qp b) v c d
  have survives : Survives residual q (k - J.card) :=
    disjoint_suffices (show q ⊆ q from fun _ h => h) packed (by omega)
  refine ⟨q.image (fun i : R => i.val),?_,card_image_le.trans size.le,?_⟩
  · intro i h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (sub (qp m))).2.1
  · intro C hc
    obtain ⟨i,m,d⟩ := survives C hc
    exact ⟨i.val,mem_image.mpr ⟨i,m,rfl⟩,(mem_filter.mp (sub (qp m))).2.2,d⟩

theorem exception_count (X : Type) [Fintype X] (k : ℕ) :
    (∑ J ∈ (univ : Finset (Finset X)).filter (fun J => J.card ≤ k),
      (k - J.card + 1)) =
    ∑ n ∈ range (min (Fintype.card X) k + 1),
      Nat.choose (Fintype.card X) n * (k - n + 1) := by
  classical
  let js := (univ : Finset (Finset X)).filter (fun J => J.card ≤ k)
  let levels := range (min (Fintype.card X) k + 1)
  calc
    _ = ∑ J ∈ js, ∑ n ∈ levels, if n = J.card then k - n + 1 else 0 := by
      apply sum_congr rfl
      intro J h
      have hm : J.card ∈ levels := mem_range.mpr
        (Nat.lt_succ_of_le (le_min (card_le_univ J) (mem_filter.mp h).2))
      simp [hm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      have hk : n ≤ k := (Nat.le_of_lt_succ (mem_range.mp hn)).trans (min_le_right _ _)
      have eq : js.filter (fun J => n = J.card) = (univ : Finset X).powersetCard n := by
        ext J
        simp [js,mem_powersetCard]
        omega
      rw [← sum_filter,eq,sum_const,card_powersetCard,card_univ,smul_eq_mul]

theorem exception_compression (I X V : Type) [Fintype I] [Fintype X]
    (A : I → Finset X) (D : I → Finset V)
    (T : TreeSupports (fun i : {i : I // (D i).Nonempty} => D i.val))
    (s : Finset I) (k : ℕ) (robust : joint_survival I X V A D s k) :
    ∃ p ⊆ s, joint_survival I X V A D p k ∧
      p.card ≤ ∑ n ∈ range (min (Fintype.card X) k + 1),
        Nat.choose (Fintype.card X) n * (k - n + 1) := by
  classical
  let js := (univ : Finset (Finset X)).filter (fun J => J.card ≤ k)
  have branch (J : Finset X) : ∃ p : Finset I, J.card ≤ k →
      p ⊆ s ∧ p.card ≤ k - J.card + 1 ∧
      ∀ C : Finset V, C.card ≤ k - J.card →
        ∃ i ∈ p, Disjoint J (A i) ∧ Disjoint C (D i) := by
    by_cases h : J.card ≤ k
    · obtain ⟨p,a,b,c⟩ := residual_selection I X V A D T s k robust J h
      exact ⟨p,fun _ => ⟨a,b,c⟩⟩
    · exact ⟨∅,fun b => (h b).elim⟩
  choose p hp using branch
  refine ⟨js.biUnion p,?_,?_,?_⟩
  · intro i hi
    obtain ⟨J,hj,m⟩ := mem_biUnion.mp hi
    exact (hp J (mem_filter.mp hj).2).1 m
  · intro J C budget
    have hj : J.card ≤ k := by omega
    obtain ⟨i,m,a,b⟩ := (hp J hj).2.2 C (by omega)
    exact ⟨i,mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_univ _,hj⟩,m⟩,a,b⟩
  · rw [← exception_count X k]
    exact exception_union js p k (fun J h => (hp J (mem_filter.mp h).2).2.1)

end VolumeII.Evidence

namespace VolumeII.Control
open Finset

theorem earlier (H A : Type) (safe : H → Prop) (legal : H → A → Prop)
    (next : H → A → H → Prop) (h : H) (n m : ℕ) (le : n ≤ m) :
    win safe legal next m h → win safe legal next n h := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun v => ih v.1

theorem finite_stabilization (H A : Type) [Fintype H] [Fintype A]
    (safe : H → Prop) (legal : H → A → Prop) (next : H → A → H → Prop) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : H, win safe legal next n h ↔
      ∃ S : Set H, h ∈ S ∧ ∀ x ∈ S, safe x ∧
        ∃ a, legal x a ∧ ∀ y, next x a y → y ∈ S := by
  classical
  have horizon (h : H) : ∃ n, win safe legal next n h → ∀ m, win safe legal next m h := by
    by_cases a : ∀ m, win safe legal next m h
    · exact ⟨0,fun _ => a⟩
    · push Not at a
      obtain ⟨m,b⟩ := a
      exact ⟨m,fun w => (b w).elim⟩
  choose d hd using horizon
  refine ⟨univ.sup d,?_⟩
  intro n hn h
  rw [← winning_policy]
  exact ⟨fun w => hd h (earlier H A safe legal next h (d h) n
    ((le_sup (f := d) (mem_univ h)).trans hn) w),fun w => w n⟩

/-- A bounded refutation either already existed at the previous horizon,
or it gives a losing successor separately for every legal first action. -/
def refuted (H A : Type) (safe : H → Prop) (legal : H → A → Prop)
    (next : H → A → H → Prop) : ℕ → H → Prop
  | 0, h => ¬ safe h
  | n+1, h => refuted H A safe legal next n h ∨
      ∀ a, legal h a → ∃ y, next h a y ∧ refuted H A safe legal next n y

theorem loss_certificate (H A : Type) (safe : H → Prop)
    (legal : H → A → Prop) (next : H → A → H → Prop) (n : ℕ) (h : H) :
    refuted H A safe legal next n h ↔ ¬ win safe legal next n h := by
  classical
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [refuted,win]
    constructor
    · rintro (old|fail) ⟨good,a,l,ok⟩
      · exact (ih h).mp old good
      · obtain ⟨y,m,b⟩ := fail a l
        exact (ih y).mp b (ok y m)
    · intro lose
      by_cases good : win safe legal next n h
      · right
        intro a l
        by_contra! all
        exact lose ⟨good,a,l,fun y m => Classical.byContradiction fun b => all y m ((ih y).mpr b)⟩
      · exact .inl ((ih h).mpr good)

end VolumeII.Control
