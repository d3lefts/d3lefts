import Code

namespace Nightfall.GeometryBeforeCoherence

instance wordFintype (n : ℕ) : Fintype (Word n) := by
  induction n with
  | zero => change Fintype (ZMod 2); infer_instance
  | succ n ih =>
    change Fintype (Word n × Word n)
    letI := ih
    infer_instance

theorem eval_zero (n : ℕ) (s : Site n) : eval n (zero n) s = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases s with ⟨i,s⟩
    change (if i = 0 then eval n (zero n) s else
      if i = 1 then eval n (zero n) s else
      eval n (add n (zero n) (zero n)) s) = 0
    rw [add_zero]
    split_ifs <;> exact ih s

theorem binary_sum_zero_iff (a b : ZMod 2) : a+b = 0 ↔ a=b := by
  fin_cases a <;> fin_cases b <;> decide

-- Every evaluation map is injective, independently of weight recursion.
theorem eval_injective (n : ℕ) : Function.Injective (eval n) := by
  induction n with
  | zero =>
    intro a b h
    exact congrFun h ()
  | succ n ih =>
    intro a b h
    rcases a with ⟨a,c⟩
    rcases b with ⟨b,d⟩
    have h0 : eval n a = eval n b := by
      funext s
      have hh := congrFun h (0,s)
      simpa [eval] using hh
    have h1 : eval n c = eval n d := by
      funext s
      have hh := congrFun h (1,s)
      simpa [eval] using hh
    rw [ih h0,ih h1]

-- The physical difference weight counts exactly the non-agreeing sites.
noncomputable def distance (n : ℕ) (a b : Word n) : ℕ :=
  ∑ s : Site n, if eval n a s = eval n b s then 0 else 1

theorem distance_eq_weight (n : ℕ) (a b : Word n) :
    distance n a b = physicalWeight n (add n a b) := by
  unfold distance physicalWeight
  apply Finset.sum_congr rfl
  intro s hs
  rw [eval_add, binary_sum_zero_iff]

theorem minimum_distance (n : ℕ) (a b : Word n) (h : a ≠ b) :
    2^n ≤ distance n a b := by
  rw [distance_eq_weight]
  exact sharp_distance.1 n (add n a b) (fun hh => h ((add_eq_zero_iff n a b).mp hh))

-- A site restriction and the exact matrix-entry formula for partial trace.
def agreesOn (n : ℕ) (S : Finset (Site n)) (a : Word n)
    (x : Site n → ZMod 2) : Prop :=
  ∀ s ∈ S, eval n a s = x s

def agreesOutside (n : ℕ) (S : Finset (Site n)) (a b : Word n) : Prop :=
  ∀ s ∉ S, eval n a s = eval n b s

theorem distance_le_region (n : ℕ) (S : Finset (Site n)) (a b : Word n)
    (h : agreesOutside n S a b) : distance n a b ≤ S.card := by
  classical
  unfold distance
  calc
    (∑ s : Site n, if eval n a s = eval n b s then 0 else 1) ≤
      ∑ s : Site n, if s ∈ S then 1 else 0 := by
        apply Finset.sum_le_sum
        intro s hs
        by_cases hS : s ∈ S
        · simp only [if_pos hS]
          split_ifs <;> omega
        · simp [h s hS,hS]
    _ = S.card := by
      rw [← Finset.sum_filter]
      have hh : Finset.univ.filter (fun s : Site n => s ∈ S) = S := by
        ext s
        simp
      rw [hh]
      simp

theorem outside_agreement_forces_equal (n : ℕ) (S : Finset (Site n))
    (hS : S.card < 2^n) (a b : Word n)
    (h : agreesOutside n S a b) : a=b := by
  by_contra hn
  have hd := minimum_distance n a b hn
  have hu := distance_le_region n S a b h
  omega

-- Entries of the reduced coherent and dephased density matrices.
-- The full site functions x,y index their restrictions to S; every possible
-- restricted basis string occurs this way. The outside equality is precisely
-- the Kronecker delta from tracing the complement.
noncomputable def coherentEntry (n : ℕ) (S : Finset (Site n))
    (x y : Site n → ZMod 2) : ℚ := by
  classical
  exact (∑ a : Word n, ∑ b : Word n,
      if agreesOn n S a x ∧ agreesOn n S b y ∧ agreesOutside n S a b then 1 else 0) /
    (Fintype.card (Word n) : ℚ)

noncomputable def dephasedEntry (n : ℕ) (S : Finset (Site n))
    (x y : Site n → ZMod 2) : ℚ := by
  classical
  exact (∑ a : Word n, ∑ b : Word n,
      if agreesOn n S a x ∧ agreesOn n S b y ∧ agreesOutside n S a b ∧ a=b then 1 else 0) /
    (Fintype.card (Word n) : ℚ)

theorem marginal_indistinguishability (n : ℕ) (S : Finset (Site n))
    (hS : S.card < 2^n) (x y : Site n → ZMod 2) :
    coherentEntry n S x y = dephasedEntry n S x y := by
  classical
  unfold coherentEntry dephasedEntry
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : agreesOn n S a x ∧ agreesOn n S b y ∧ agreesOutside n S a b
  · have he : a=b := outside_agreement_forces_equal n S hS a b h.2.2
    simp [h.1,h.2.1,h.2.2,he]
  · have h' : ¬ (agreesOn n S a x ∧ agreesOn n S b y ∧ agreesOutside n S a b ∧ a=b) := by
      intro hh
      exact h ⟨hh.1,hh.2.1,hh.2.2.1⟩
    simp [h,h']

end Nightfall.GeometryBeforeCoherence
