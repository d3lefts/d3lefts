import VolumeII.Tests
/-! Exact implication from the executable certificate conditions to physical deadlines. -/
namespace VolumeII.Packed
open Finset Deadline Arrival Parity
open Cases (Word announced fixed)
theorem certified_sound {n b : ℕ} {w : Word} {s : Mask} (t : 78 ≤ n)
    (h : certified n b w s) :
    paid (scheduled w) ≤ b ∧ legalPlan n (scheduled w) ∧ lossless (mask (scheduled w) s) n := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,check_sound n w s t h.2⟩

theorem unused {w : Plan} {s r : Mask} (inc : s ⊆ r) (u : ∀ i, i ∉ s → w i = ∅) :
    mask w s = mask w r := by
  funext t j
  unfold mask
  have a : (∑ i ∈ s, coeff w (Network.contacts j) t i) =
      ∑ i ∈ r, coeff w (Network.contacts j) t i := by
    apply sum_subset inc
    intro i _ m
    simp [coeff,u i m]
  rw [a]

def NamedBudget (d : ℕ) := ∀ r : Mask, 4 ≤ r.card →
  ∃ (w : Plan) (n : ℕ), paid w+n ≤ d ∧ legalPlan n w ∧ lossless (mask w r) n
def FixedBudget (b d : ℕ) := ∃ (w : Plan) (n : ℕ),
  paid w ≤ b ∧ paid w+n ≤ d ∧ legalPlan n w ∧ ∀ s : Mask, 4 ≤ s.card → lossless (mask w s) n

theorem theorem18_1 (pass : namedTest) : IsLeast {d | NamedBudget d} 242 := by
  constructor
  · intro r h
    obtain ⟨s,sub,n⟩ := exists_subset_card_eq h
    have a := pass s
      (mem_powersetCard.mpr ⟨subset_univ _,n⟩)
    simp only [named,Bool.and_eq_true,decide_eq_true_eq] at a
    have u := a.1
    obtain ⟨b,legal,full⟩ := certified_sound (by decide) a.2
    exact ⟨scheduled (chosen s),234,by omega,legal,by rwa [←unused sub u]⟩
  · intro d h
    let s : Mask := {0,1,2,3}
    obtain ⟨w,n,k,_,f⟩ := h s (by decide)
    exact (announced_deadline (s:=s) (by decide) le_rfl f).2.2.trans k

theorem fixed_upper {n b : ℕ} {w : Word} (t : 78 ≤ n) (pass : allTest n b w) :
    FixedBudget b (b+n) := by
  have a (s : Mask) (m : 4 ≤ s.card) := certified_sound (n:=n) (b:=b) (w:=w) (s:=s) t
    (pass s m)
  obtain ⟨c,l,_⟩ := a univ (by decide)
  exact ⟨_,n,c,by omega,l,fun s m => (a s m).2.2⟩

theorem theorem18_2
    (short : allTest 256 16 fixed[0]!.2)
    (fast : allTest 237 21 fixed[5]!.2) :
    IsLeast {b | ∃ d, FixedBudget b d} 16 ∧ FixedBudget 16 272 ∧
    FixedBudget 21 258 ∧ ∀ b d, FixedBudget b d → 252 ≤ d := by
  have p := fixed_upper (by decide) short
  have q := fixed_upper (by decide) fast
  refine ⟨⟨⟨_,p⟩,?_⟩,p,q,?_⟩
  · rintro b ⟨d,w,n,c,_,_,f⟩
    exact (physical_fixed_lower n b w c f).1
  · rintro b d ⟨w,n,_,c,_,f⟩
    exact (physical_fixed_lower n _ w le_rfl f).2.trans c
end VolumeII.Packed
