import Truncation

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section

abbrev BinaryVector (q : ℕ) := Fin q → ZMod 2
abbrev Factor (q : ℕ) := { v : BinaryVector q // v ≠ 0 }
abbrev PureRow (q L : ℕ) := Fin L → Factor q
abbrev TensorSpace (q L : ℕ) := (Fin L → Fin q) → ZMod 2

def pureTensor {q L : ℕ} (row : PureRow q L) : TensorSpace q L :=
  fun j => ∏ k, (row k).val (j k)

def varying {I : Type*} [DecidableEq I] {q L : ℕ}
    (rows : I → PureRow q L) (S : Finset I) : Finset (Fin L) :=
  univ.filter (fun j => ∃ i ∈ S, ∃ k ∈ S, rows i j ≠ rows k j)

/-- Use the exact coordinate tensor representation rather than an
unproved tensor-splitting axiom. -/
def tensorStep {U K : Type*} (p : U → ZMod 2) (a : K → ZMod 2) :
    U × K → ZMod 2 := fun x => p x.1 * a x.2

theorem nonzero_coordinate {K : Type*} (a : K → ZMod 2) (ha : a ≠ 0) :
    ∃ k, a k = 1 := by
  by_contra! h
  apply ha
  funext k
  exact (bit_cases (a k)).resolve_right (h k)

/-- The tensorized independent prefix rows remain independent, even
though their newly appended nonzero factors need not agree. -/
theorem append_independent {J U K : Type*} [Fintype J]
    (p : J → U → ZMod 2) (a : J → K → ZMod 2)
    (hp : LinearIndependent (ZMod 2) p) (ha : ∀ j, a j ≠ 0) :
    LinearIndependent (ZMod 2) (fun j => tensorStep (p j) (a j)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro c hc j
  obtain ⟨k,hk⟩ := nonzero_coordinate (a j) (ha j)
  have hslice : (∑ l : J, (c l*a l k) • p l) = 0 := by
    funext u
    have h := congrFun hc (u,k)
    simpa [tensorStep,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using h
  have hz := hp (fun l => c l*a l k) hslice j
  simpa [hk] using hz

/-- Comparing the old and new coefficient expansions at each local
coordinate is the equality-case algebra of Lemma 4.1. -/
theorem compare_expansions {J U K : Type*} [Fintype J]
    (p : J → U → ZMod 2) (b : J → K → ZMod 2)
    (P : U → ZMod 2) (a : K → ZMod 2) (c e : J → ZMod 2)
    (hp : LinearIndependent (ZMod 2) p)
    (hc : P = ∑ j,c j • p j)
    (he : tensorStep P a = ∑ j,e j • tensorStep (p j) (b j)) :
    ∀ j k, c j*a k=e j*b j k := by
  classical
  have hind := Fintype.linearIndependent_iff.mp hp
  intro j k
  have hsum : (∑ l : J, (c l*a k-e l*b l k) • p l)=0 := by
    funext u
    have h := congrFun he (u,k)
    rw [hc] at h
    simp only [tensorStep,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_mul,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul] at h
    apply sub_eq_zero.mpr
    convert h using 1 <;>
      (rw [Finset.sum_mul] <;> apply Finset.sum_congr rfl <;> intro l hl <;> ring)
  exact sub_eq_zero.mp (hind _ hsum j)

theorem matching_factor_of_coefficient {K : Type*} (a b : K → ZMod 2)
    (ha : a≠0) (hb : b≠0) (c e : ZMod 2)
    (h : ∀ k,c*a k=e*b k) :
    c=e ∧ (c≠0 → a=b) := by
  rcases bit_cases c with hc|hc <;> rcases bit_cases e with he|he
  · simp [hc,he]
  · obtain ⟨k,hk⟩ := nonzero_coordinate b hb
    have h' := h k
    simp [hc,he,hk] at h'
  · obtain ⟨k,hk⟩ := nonzero_coordinate a ha
    have h' := h k
    simp [hc,he,hk] at h'
  · refine ⟨hc.trans he.symm,?_⟩
    intro _
    funext k
    simpa [hc,he] using h k

/-- A varying site must be charged a strict prefix-rank increment.
This lemma sums the charges; proving the actual equal-rank split for
the full connected family is a separate source obligation. -/
theorem charge_prefix_rank (L : ℕ) (r : ℕ → ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range L)
    (hmono : ∀ j < L,r j ≤ r (j+1))
    (hstrict : ∀ j ∈ S,r j < r (j+1)) :
    S.card+r 0 ≤ r L := by
  induction L generalizing S with
  | zero => have h : S=∅ := by simpa using hS
            simp [h]
  | succ L ih =>
    have hsub : S.erase L ⊆ Finset.range L := by
      intro j hj
      have hj' := Finset.mem_erase.mp hj
      have hj'' := Finset.mem_range.mp (hS hj'.2)
      exact Finset.mem_range.mpr (by omega)
    have hb := ih (S.erase L) hsub (fun j hj=>hmono j (by omega))
      (fun j hj=>hstrict j (Finset.mem_erase.mp hj).2)
    by_cases hL : L ∈ S
    · have hc := Finset.card_erase_add_one hL
      have hlast := hstrict L hL
      omega
    · rw [Finset.erase_eq_of_not_mem hL] at hb
      have hlast := hmono L (by omega)
      omega

theorem anchored_increment_bound (s t L : ℕ) (r : ℕ → ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range L) (hmono : ∀ j < L,r j≤r(j+1))
    (hstrict : ∀ j ∈ S,r j<r(j+1))
    (hstart : s≤r 0) (hfinal : r L≤s+t-1) (ht : 0<t) :
    S.card≤t-1 := by
  have h := charge_prefix_rank L r S hS hmono hstrict
  omega

/-- Union budget from the actual anchored inequality for each circuit.
This is the counting bridge, not a substitute for the equal-rank
connectedness proof or the full encoding of fiber representations. -/
theorem extra_site_union_bound {C Site : Type*} [DecidableEq Site]
    (cs : Finset C) (extra : C → Finset Site) (n : C → ℕ)
    (d : ℕ) (hne : cs.Nonempty)
    (hper : ∀ c ∈ cs,(extra c).card+1≤n c)
    (hsum : (∑ c ∈ cs,n c)≤d) :
    (cs.biUnion extra).card≤d-1 := by
  classical
  have hc := Finset.card_biUnion_le (s:=cs) (f:=extra)
  have hper' := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hper'
  have hp := Finset.card_pos.mpr hne
  omega

/-- Exact finite upper bound in Theorem 2.2, in the coordinate model.
Bell is the number of equivalence relations on a set of d+1 elements. -/
def bellNumber (n : ℕ) : ℕ :=
  Nat.card {R : Fin n → Fin n → Bool //
    Equivalence (fun i j => R i j = true)}

def tensorFiberUpper (q L d : ℕ) : ℕ :=
  bellNumber (d+1) *
    (∑ j ∈ Finset.range (min L (d-1)+1), L.choose j) *
    (∑ v ∈ Finset.range (d+1), (d*(2^q-1)^(2*d-2)).choose v)

/-- Target propositions only, pending assembly of the full combinatorial
count, sharpness construction and restricted-label identification. -/
def TensorUpperClaim (q L d : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (rows : I → PureRow q L),
    Function.Injective rows → 2≤q → 1≤L → 1≤d →
      K (fun i => pureTensor (rows i)) d ≤ tensorFiberUpper q L d

def TensorLowerClaim (q L d : ℕ) : Prop :=
  2≤q → 1≤L → 1≤d → d-1≤L →
    L.choose (d-1) ≤ K (fun row : PureRow q L => pureTensor row) d

end
end Nightfall.BinaryCharacterV1
