import Mathlib

/-!
Observation Capacity v0.2 — source preparation only, no compiler run.
The variational endpoints below use a genuine entropy-roof infimum.
The instrument/entropy refinement and operational LOCC bridges are explicitly
hypotheses until separately proved for the physical models (see PLAN.md).
-/
namespace Nightfall.ObservationCapacity

open scoped BigOperators

structure MixModel (S : Type*) where
  mix : (n : ℕ) → (Fin n → ℝ) → (Fin n → S) → S
  entropy : S → ℝ
  single : ∀ s, mix 1 (fun _ => 1) (fun _ => s) = s
  concavity : ∀ (n : ℕ) (w : Fin n → ℝ) (x : Fin n → S),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∑ i, w i * entropy (x i)) ≤ entropy (mix n w x)

structure Ensemble {S : Type*} (M : MixModel S) (Q : S → Prop) (s : S) where
  n : ℕ
  weight : Fin n → ℝ
  state : Fin n → S
  nonneg : ∀ i, 0 ≤ weight i
  normalized : (∑ i, weight i) = 1
  allowed : ∀ i, Q (state i)
  realizes : M.mix n weight state = s

def Ensemble.cost {S : Type*} {M : MixModel S} {Q : S → Prop} {s : S}
    (e : Ensemble M Q s) : ℝ :=
  M.entropy s - ∑ i, e.weight i * M.entropy (e.state i)

def costs {S : Type*} (M : MixModel S) (Q : S → Prop) (s : S) : Set ℝ :=
  Set.range (fun e : Ensemble M Q s => e.cost)

noncomputable def generation {S : Type*} (M : MixModel S) (Q : S → Prop)
    (s : S) : ℝ := sInf (costs M Q s)

section Roof
variable {S : Type*} (M : MixModel S) (Q : S → Prop)

def singleton (s : S) (hs : Q s) : Ensemble M Q s where
  n := 1
  weight := fun _ => 1
  state := fun _ => s
  nonneg := by intro i; norm_num
  normalized := by simp
  allowed := by intro i; exact hs
  realizes := M.single s

theorem cost_nonneg {s : S} (e : Ensemble M Q s) : 0 ≤ e.cost := by
  have h := M.concavity e.n e.weight e.state e.nonneg e.normalized
  rw [e.realizes] at h
  exact sub_nonneg.mpr h

theorem costs_bddBelow (s : S) : BddBelow (costs M Q s) := by
  refine ⟨0, ?_⟩
  rintro r ⟨e, rfl⟩
  exact cost_nonneg M Q e

theorem costs_nonempty {s : S} (hs : Nonempty (Ensemble M Q s)) :
    (costs M Q s).Nonempty := by
  rcases hs with ⟨e⟩
  exact ⟨e.cost, ⟨e, rfl⟩⟩

theorem generation_le_cost {s : S} (e : Ensemble M Q s) :
    generation M Q s ≤ e.cost :=
  csInf_le (costs_bddBelow M Q s) ⟨e, rfl⟩

theorem generation_nonneg {s : S} (hs : Nonempty (Ensemble M Q s)) :
    0 ≤ generation M Q s := by
  apply le_csInf (costs_nonempty M Q hs)
  rintro r ⟨e, rfl⟩
  exact cost_nonneg M Q e

theorem generation_zero {s : S} (hs : Q s) : generation M Q s = 0 := by
  have h := generation_le_cost M Q (singleton M Q s hs)
  have hz : (singleton M Q s hs).cost = 0 := by
    simp [Ensemble.cost, singleton]
  rw [hz] at h
  exact le_antisymm h (generation_nonneg M Q ⟨singleton M Q s hs⟩)

/-- Finite weighted refinement ledger, given the two actual information
inequalities and the Bayes reindexing identity. No optimization hypothesis. -/
theorem flagged_refinement {I Y : Type*} [Fintype I] [Fintype Y]
    (w : I → ℝ) (p : Y → ℝ) (posterior : Y → I → ℝ)
    (g chi : Y → ℝ) (guy : I → Y → ℝ) (gu : I → ℝ)
    (initial leak : ℝ)
    (hp : ∀ y, 0 ≤ p y)
    (hrefine : ∀ y, g y ≤ chi y + ∑ i, posterior y i * guy i y)
    (hdata : (∑ y, p y * chi y) ≤ initial - leak)
    (hbayes : (∑ y, p y * ∑ i, posterior y i * guy i y) =
      ∑ i, w i * gu i) :
    (∑ y, p y * g y) ≤ initial - leak + ∑ i, w i * gu i := by
  calc
    (∑ y, p y * g y) ≤ ∑ y, p y * (chi y + ∑ i, posterior y i * guy i y) := by
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hrefine y) (hp y)
    _ = (∑ y, p y * chi y) + ∑ y, p y * ∑ i, posterior y i * guy i y := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ initial - leak + ∑ i, w i * gu i := by
      rw [hbayes]
      exact add_le_add_right hdata _

/-- Actual infimum argument, no assumed optimal-ensemble attainment.
Refinement must hold for every allowed initial ensemble, not merely one. -/
theorem amortized_upper (avg : S → ℝ) (b : ℝ)
    (hrefine : ∀ s (e : Ensemble M Q s),
      avg s ≤ e.cost + ∑ i, e.weight i * avg (e.state i))
    (hfree : ∀ s, Q s → avg s ≤ b)
    {s : S} (hs : Nonempty (Ensemble M Q s)) :
    avg s - generation M Q s ≤ b := by
  have h : avg s - b ≤ generation M Q s := by
    apply le_csInf (costs_nonempty M Q hs)
    rintro r ⟨e, rfl⟩
    have havg : (∑ i, e.weight i * avg (e.state i)) ≤ b := by
      calc
        _ ≤ ∑ i, e.weight i * b := by
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hfree _ (e.allowed i)) (e.nonneg i)
        _ = b := by rw [← Finset.sum_mul, e.normalized, one_mul]
    have he := hrefine s e
    linarith
  linarith

/-- Equality of all real upper bounds, hence equality of suprema whenever
the value sets are nonempty and bounded. This is the abstract roof endpoint;
hrefine is discharged by instrument-specific refinement and data processing. -/
theorem amortization_upperBound_iff (avg : S → ℝ) (b : ℝ)
    (hrefine : ∀ s (e : Ensemble M Q s),
      avg s ≤ e.cost + ∑ i, e.weight i * avg (e.state i)) :
    (∀ s, Nonempty (Ensemble M Q s) → avg s - generation M Q s ≤ b) ↔
    (∀ s, Q s → avg s ≤ b) := by
  constructor
  · intro h s hs
    have h' := h s ⟨singleton M Q s hs⟩
    rw [generation_zero M Q hs, sub_zero] at h'
    exact h'
  · intro h s hs
    exact amortized_upper M Q avg b hrefine h hs

def freeGains (avg : S → ℝ) : Set ℝ :=
  {r | ∃ s, Q s ∧ avg s = r}

def netGains (avg : S → ℝ) : Set ℝ :=
  {r | ∃ s, Nonempty (Ensemble M Q s) ∧ avg s - generation M Q s = r}

theorem amortization_sup (avg : S → ℝ)
    (hrefine : ∀ s (e : Ensemble M Q s),
      avg s ≤ e.cost + ∑ i, e.weight i * avg (e.state i))
    (hne : ∃ s, Q s) (hbd : BddAbove (freeGains Q avg)) :
    sSup (netGains M Q avg) = sSup (freeGains Q avg) := by
  obtain ⟨s, hs⟩ := hne
  have hfne : (freeGains Q avg).Nonempty := ⟨avg s, s, hs, rfl⟩
  have hincl : freeGains Q avg ⊆ netGains M Q avg := by
    rintro r ⟨x, hx, hr⟩
    refine ⟨x, ⟨singleton M Q x hx⟩, ?_⟩
    rw [generation_zero M Q hx, sub_zero, hr]
  have hnne : (netGains M Q avg).Nonempty := ⟨avg s, hincl ⟨s, hs, rfl⟩⟩
  have hfree : ∀ x, Q x → avg x ≤ sSup (freeGains Q avg) := by
    intro x hx
    exact le_csSup hbd ⟨x, hx, rfl⟩
  have hub : ∀ r ∈ netGains M Q avg, r ≤ sSup (freeGains Q avg) := by
    rintro r ⟨x, hx, hr⟩
    rw [← hr]
    exact amortized_upper M Q avg _ hrefine hfree hx
  have hbnet : BddAbove (netGains M Q avg) := ⟨_, hub⟩
  apply le_antisymm
  · exact csSup_le hnne hub
  · apply csSup_le hfne
    intro r hr
    exact le_csSup hbnet (hincl hr)

end Roof

section Additive
variable {H : Type*} [AddCommGroup H]

/-- Translation identifies every attained sum fiber with the actual
kernel of the summation homomorphism. -/
def sumFiberEquiv {G : Type*} [AddCommGroup G]
    (f : G →+ H) (x : G) :
    {z : G // f z = 0} ≃ {z : G // f z = f x} where
  toFun k := ⟨x + k.val, by rw [map_add, k.property, add_zero]⟩
  invFun y := ⟨y.val - x, by rw [map_sub, y.property, sub_self]⟩
  left_inv k := by
    apply Subtype.ext
    change x + k.val - x = k.val
    abel
  right_inv y := by
    apply Subtype.ext
    change x + (y.val - x) = y.val
    abel

theorem sumFiber_card {G : Type*} [AddCommGroup G]
    (f : G →+ H) (x : G) :
    Nat.card {z : G // f z = f x} = Nat.card {z : G // f z = 0} :=
  Nat.card_congr (sumFiberEquiv f x).symm

def localSum (A B : AddSubgroup H) (x : A × B) : H :=
  (x.1 : H) + (x.2 : H)

/-- Explicit collision-group parametrization, with no cardinality premise. -/
def intersectionFiberEquiv (A B : AddSubgroup H) (a : A) (b : B) :
    (A ⊓ B : AddSubgroup H) ≃
      {x : A × B // localSum A B x = (a : H) + (b : H)} where
  toFun j := ⟨(⟨(a : H) + (j : H), A.add_mem a.property j.property.1⟩,
               ⟨(b : H) - (j : H), B.sub_mem b.property j.property.2⟩), by
    change (a : H) + (j : H) + ((b : H) - (j : H)) = (a : H) + (b : H)
    abel⟩
  invFun x := ⟨(x.val.1 : H) - (a : H), by
    constructor
    · exact A.sub_mem x.val.1.property a.property
    · have he : (x.val.1 : H) - (a : H) = (b : H) - (x.val.2 : H) := by
        calc
          _ = localSum A B x.val - (a : H) - (x.val.2 : H) := by
            unfold localSum
            abel
          _ = _ := by rw [x.property]; abel
      rw [he]
      exact B.sub_mem b.property x.val.2.property⟩
  left_inv j := by
    apply Subtype.ext
    change (a : H) + (j : H) - (a : H) = (j : H)
    abel
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (a : H) + ((x.val.1 : H) - (a : H)) = (x.val.1 : H)
      abel
    · apply Subtype.ext
      change (b : H) - ((x.val.1 : H) - (a : H)) = (x.val.2 : H)
      have h := x.property
      change (x.val.1 : H) + (x.val.2 : H) = (a : H) + (b : H) at h
      calc
        _ = ((a : H) + (b : H)) - (x.val.1 : H) := by abel
        _ = _ := by rw [← h]; abel

theorem intersectionFiber_card (A B : AddSubgroup H) (a : A) (b : B) :
    Nat.card {x : A × B // localSum A B x = (a : H) + (b : H)} =
    Nat.card (A ⊓ B : AddSubgroup H) :=
  Nat.card_congr (intersectionFiberEquiv A B a b).symm

/-- Any rectangle contained in a sum fiber has constant local images. -/
theorem rectangle_constant {X Z : Type*} (f : X → H) (g : Z → H)
    (U : Set X) (V : Set Z) (y : H)
    (h : ∀ a ∈ U, ∀ b ∈ V, f a + g b = y)
    {a a' : X} {b b' : Z} (ha : a ∈ U) (ha' : a' ∈ U)
    (hb : b ∈ V) (hb' : b' ∈ V) :
    f a = f a' ∧ g b = g b' := by
  constructor
  · exact add_right_cancel ((h a ha b hb).trans (h a' ha' b hb).symm)
  · exact add_left_cancel ((h a ha b hb).trans (h a ha b' hb').symm)

/-- Same sum implies same local cosets modulo the intersection. -/
theorem same_sum_intersection (A B : AddSubgroup H)
    (a a' : A) (b b' : B)
    (h : (a : H) + (b : H) = (a' : H) + (b' : H)) :
    (a : H) - (a' : H) ∈ (A ⊓ B : AddSubgroup H) ∧
    (b : H) - (b' : H) ∈ (A ⊓ B : AddSubgroup H) := by
  have he : (a : H) - (a' : H) = (b' : H) - (b : H) := by
    calc
      _ = ((a : H) + (b : H)) - (a' : H) - (b : H) := by abel
      _ = _ := by rw [h]; abel
  have hf : (b : H) - (b' : H) = (a' : H) - (a : H) := by
    calc
      _ = ((a : H) + (b : H)) - (a : H) - (b' : H) := by abel
      _ = _ := by rw [h]; abel
  constructor
  · constructor
    · exact A.sub_mem a.property a'.property
    · rw [he]; exact B.sub_mem b'.property b.property
  · constructor
    · rw [hf]; exact A.sub_mem a'.property a.property
    · exact B.sub_mem b.property b'.property

end Additive

section Meter
variable {J : Type*} [AddCommGroup J]

/-- Unique shared-meter index for each consistent pair of readouts. -/
theorem meter_index (s t u v : J) :
    (∃! k : J, k + s = u ∧ k - t = v) ↔ u - v = s + t := by
  constructor
  · rintro ⟨k, ⟨hu, hv⟩, _⟩
    rw [← hu, ← hv]
    abel
  · intro h
    refine ⟨u - s, ⟨by abel, ?_⟩, ?_⟩
    · calc
        u - s - t = u - (s + t) := by abel
        _ = v := by rw [← h]; abel
    · intro k hk
      calc
        k = k + s - s := by abel
        _ = u - s := by rw [hk.1]

variable [Fintype J] [DecidableEq J]

/-- Actual diagonal Kraus amplitude on the image-sector labels. -/
def meterAmp (c : ℂ) (s t u v : J) : ℂ :=
  ∑ k : J, if k + s = u ∧ k - t = v then c else 0

theorem meterAmp_eq (c : ℂ) (s t u v : J) :
    meterAmp c s t u v = if u - v = s + t then c else 0 := by
  classical
  by_cases h : u - v = s + t
  · obtain ⟨k, hk, hu⟩ := (meter_index s t u v).mpr h
    rw [if_pos h, meterAmp]
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hj
      exact if_neg (fun hj' => hj (hu j hj'))
    · simp
  · rw [if_neg h, meterAmp]
    apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    intro hk
    apply h
    rw [← hk.1, ← hk.2]
    abel

/-- Density-matrix entry after coarse graining all meter readouts
with u-v=y. This is the selective Lüders map, not merely its POVM. -/
def branchEntry (c : ℂ) (y s t s' t' : J) (z : ℂ) : ℂ :=
  ∑ v : J, meterAmp c s t (y + v) v *
    star (meterAmp c s' t' (y + v) v) * z

theorem branchEntry_eq (c : ℂ) (hc : (Fintype.card J : ℂ) * (c * star c) = 1)
    (y s t s' t' : J) (z : ℂ) :
    branchEntry c y s t s' t' z =
      if s + t = y ∧ s' + t' = y then z else 0 := by
  classical
  have hsub (v : J) : y + v - v = y := by abel
  simp only [branchEntry, meterAmp_eq, hsub]
  by_cases h : s + t = y
  · by_cases h' : s' + t' = y
    · simp only [h, h', true_and, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc
        (Fintype.card J : ℂ) * (c * star c * z) =
            ((Fintype.card J : ℂ) * (c * star c)) * z := by ring
        _ = z := by rw [hc, one_mul]
    · have hn : y ≠ s' + t' := Ne.symm h'
      simp [h, h', hn]
  · have hn : y ≠ s + t := Ne.symm h
    simp [h, hn]

/-- Reduced density matrix in the orthogonal local image-fiber basis. -/
def reducedEntry (c : ℂ) (y i i' : J) : ℂ :=
  ∑ j : J, (if i + j = y then c else 0) *
    star (if i' + j = y then c else 0)

theorem reducedEntry_eq (c : ℂ) (y i i' : J) :
    reducedEntry c y i i' = if i = i' then c * star c else 0 := by
  classical
  let j0 := y - i
  have hj0 : i + j0 = y := by dsimp [j0]; abel
  unfold reducedEntry
  rw [Finset.sum_eq_single j0]
  · by_cases h : i = i'
    · subst i'
      simp [hj0]
    · have hn : i' + j0 ≠ y := by
        intro he
        exact h (add_right_cancel (hj0.trans he.symm))
      simp [h, hj0, hn]
  · intro j _ hj
    have hn : i + j ≠ y := by
      intro he
      exact hj (add_left_cancel (he.trans hj0.symm))
    simp [hn]
  · simp

end Meter

#print axioms generation_zero
#print axioms flagged_refinement
#print axioms amortized_upper
#print axioms amortization_upperBound_iff
#print axioms amortization_sup
#print axioms sumFiber_card
#print axioms intersectionFiber_card
#print axioms rectangle_constant
#print axioms same_sum_intersection
#print axioms meter_index
#print axioms meterAmp_eq
#print axioms branchEntry_eq
#print axioms reducedEntry_eq

end Nightfall.ObservationCapacity
