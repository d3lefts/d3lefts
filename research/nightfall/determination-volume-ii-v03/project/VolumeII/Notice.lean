import VolumeII.Covering
import VolumeII.Cases
namespace VolumeII.Covering
open Finset

abbrev Plan := P → Finset (Fin 3)
def good (w : Plan) (live : S) :=
  ∀ E : S, 5 ≤ E.card → 2 ≤ ((E ∩ live).biUnion w).card
def cost (w : Plan) := ∑ i, (w i).card
def Protocol (m b : ℕ) :=
  ∃ A : Finset Plan, A.card ≤ m ∧ (∀ w ∈ A, cost w ≤ b) ∧
    ∀ live : S, 4 ≤ live.card → ∃ w ∈ A, good w live
def roster (w : Plan) := univ.filter fun i => 2 ≤ (w i).card

theorem private_test (s : S) (h : s.card = 4) (w : Plan) (win : good w s) :
    s ⊆ roster w := by
  intro i mi
  have a : (insert i sᶜ ∩ s : S) = {i} := by ext j;simp;grind
  have b : 5 ≤ (insert i sᶜ : S).card := by
    rw [card_insert_of_notMem (by simpa),card_compl,h];decide
  have e := win _ b
  rw [a] at e
  exact mem_filter.mpr ⟨mem_univ _,by simpa using e⟩

theorem roster_bound (w : Plan) : 2*(roster w).card ≤ cost w := by
  have a := sum_le_sum (s:=roster w) (f:=fun _ => 2) (g:=fun i => (w i).card)
    (fun i h => (mem_filter.mp h).2)
  rw [sum_const,smul_eq_mul,mul_comm] at a
  exact a.trans (sum_le_sum_of_subset (subset_univ _))

def rounds (b : S) : Plan := fun i => if i ∈ b then {0,1} else ∅

theorem two_rounds (b s : S) (n : s.card = 4) (inc : s ⊆ b) (live : S) (d : s ⊆ live) :
    good (rounds b) live := by
  intro E e
  have k := card_union_add_card_inter E s
  have u : (E ∪ s).card ≤ 8 := card_le_univ _
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < (E ∩ s).card by omega)
  obtain ⟨b',c⟩ := mem_inter.mp a
  have sub : rounds b i ⊆ (E ∩ live).biUnion (rounds b) :=
    subset_biUnion_of_mem _ (mem_inter.mpr ⟨b',d c⟩)
  have h : (rounds b i).card = 2 := by rw [rounds,ite_eq_left (inc c)];decide
  exact h.ge.trans (card_le_card sub)

theorem message_iff (k b m : ℕ) (hi : k ≤ 8) (l : 2*k ≤ b) (u : b ≤ 2*k+1) :
    Protocol m b ↔ ∃ B, Cover k B ∧ B.card ≤ m := by
  constructor
  · rintro ⟨A,n,h,g⟩
    have enlarge (w : Plan) : ∃ R : S, R.card = k ∧ (w ∈ A → roster w ⊆ R) := by
      by_cases q : w ∈ A
      · obtain ⟨R,a,d⟩ := exists_superset_card_eq
          (show (roster w).card ≤ k by have := h _ q; have := roster_bound w;omega)
          (show k ≤ Fintype.card P from hi)
        exact ⟨R,d,fun _ => a⟩
      · obtain ⟨R,_,d⟩ := exists_subset_card_eq (s:=(univ : S))
          (show k ≤ (univ:S).card by simpa [P])
        exact ⟨R,d,fun p => (q p).elim⟩
    choose R e a using enlarge
    refine ⟨A.image R,⟨?_,?_⟩,card_image_le.trans n⟩
    · intro r mr
      obtain ⟨w,_,rfl⟩ := mem_image.mp mr
      exact e w
    · intro s hs
      obtain ⟨w,mw,p⟩ := g s hs.ge
      exact ⟨R w,mem_image_of_mem _ mw,(private_test s hs w p).trans (a w mw)⟩
  · rintro ⟨B,⟨h,g⟩,n⟩
    refine ⟨B.image rounds,card_image_le.trans n,?_,?_⟩
    · intro w mw
      obtain ⟨r,mr,rfl⟩ := mem_image.mp mw
      have e (i : P) : (rounds r i).card = if i ∈ r then 2 else 0 := by
        by_cases q : i ∈ r <;> simp [rounds,q]
      unfold cost
      simp_rw [e]
      rw [←sum_filter]
      simpa [h _ mr,mul_comm] using l
    · intro live d
      obtain ⟨s,sub,sz⟩ := exists_subset_card_eq d
      obtain ⟨r,mr,inc⟩ := g s sz
      exact ⟨_,mem_image_of_mem rounds mr,two_rounds r s sz inc _ sub⟩

def messages : ℕ → ℕ
  | 4 => 70 | 5 => 20 | 6 => 7 | 7 => 5 | 8 => 1 | _ => 0
def family (k : ℕ) : Finset S :=
  (Cases.rosters[k-4]!.map fun r => univ.filter fun i : P => r.testBit i.val).toFinset

def feasible (k : ℕ) (B : Finset S) :=
  B.card = messages k ∧ (∀ b ∈ B, b.card = k) ∧
  ∀ s ∈ (univ : S).powersetCard 4, ∃ b ∈ B, s ⊆ b
instance (k : ℕ) (B : Finset S) : Decidable (feasible k B) := by unfold feasible;infer_instance

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
theorem build (k : ℕ) (a : 4 ≤ k) (d : k ≤ 8) : feasible k (family k) := by
  interval_cases k <;> decide +kernel

theorem theorem19_1 (k b m : ℕ) (a : 4 ≤ k) (d : k ≤ 8) (l : 2*k ≤ b) (u : b ≤ 2*k+1) :
    Protocol m b ↔ messages k ≤ m := by
  rw [message_iff k b m d l u]
  constructor
  · rintro ⟨B,h,bm⟩
    apply le_trans _ bm
    interval_cases k
    · exact four h
    · exact five h
    · exact six h
    · exact seven_roster h
    · exact eight h
  · intro e
    obtain ⟨n,c,g⟩ := build k a d
    exact ⟨_,⟨c,fun s t => g s (mem_powersetCard.mpr ⟨subset_univ _,t⟩)⟩,n.le.trans e⟩
end VolumeII.Covering
