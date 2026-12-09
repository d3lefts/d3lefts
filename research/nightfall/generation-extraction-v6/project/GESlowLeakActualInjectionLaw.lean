import Mathlib

namespace Nightfall.GEv6.InjectionLaw
open Finset
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Push forward a uniform choice on an actual finite sample space. -/
def uniformPush {X T : Type} [DecidableEq X] [Fintype T] (f : T → X) (x : X) : ℝ :=
  (∑ t, if f t=x then (1:ℝ) else 0)/(Fintype.card T:ℝ)

theorem uniform_push_nonneg {X T : Type} [DecidableEq X] [Fintype T] (f : T → X) (x : X) :
    0≤uniformPush f x := by
  unfold uniformPush
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)

theorem uniform_push_total {X T : Type} [DecidableEq X] [Fintype X] [Fintype T] [Nonempty T]
    (f : T → X) : ∑ x,uniformPush f x=1 := by
  unfold uniformPush
  rw [← Finset.sum_div,Finset.sum_comm]
  have h (t : T) : (∑ x, if f t=x then (1:ℝ) else 0)=1 := by
    rw [sum_eq_single (f t)]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  simp_rw [h]
  simp [nsmul_eq_mul,ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos : 0<Fintype.card T))]

def embedByCard {U V : Type} [Fintype U] [Fintype V] (h : Fintype.card U≤Fintype.card V) : U ↪ V :=
  let small := Fintype.equivFin U
  let large := Fintype.equivFin V
  small.toEmbedding.trans <|
    ((⟨fun i : Fin (Fintype.card U) => (⟨i.val,lt_of_lt_of_le i.isLt h⟩ : Fin (Fintype.card V)),
      fun i j e => Fin.ext (congrArg (fun t : Fin (Fintype.card V) => t.val) e)⟩ : Fin (Fintype.card U) ↪ Fin (Fintype.card V))).trans
      large.symm.toEmbedding

abbrev Occupied {r : ℕ} (keys : I → Fin r) := ↥((univ : Finset I).image keys)

def occupiedAt {r : ℕ} (keys : I → Fin r) (i : I) : Occupied keys :=
  ⟨keys i,mem_image_of_mem keys (mem_univ i)⟩

theorem occupied_card_le {r : ℕ} (keys : I → Fin r) :
    Fintype.card (Occupied keys)≤Fintype.card I := by
  have h : ((univ : Finset I).image keys).card ≤ (univ : Finset I).card := Finset.card_image_le
  simpa using h

def sourcedLabel (h : Fintype.card I≤Fintype.card A) {r : ℕ}
    (keys : I → Fin r) (π : Equiv.Perm A) (i : I) : A :=
  π (embedByCard ((occupied_card_le keys).trans h) (occupiedAt keys i))

theorem sourced_label_eq_iff (h : Fintype.card I≤Fintype.card A) {r : ℕ}
    (keys : I → Fin r) (π : Equiv.Perm A) (i j : I) :
    sourcedLabel h keys π i=sourcedLabel h keys π j ↔ keys i=keys j := by
  constructor
  · intro he
    have hq := (embedByCard ((occupied_card_le keys).trans h)).injective (π.injective he)
    exact congrArg Subtype.val hq
  · intro he
    have hq : occupiedAt keys i=occupiedAt keys j := Subtype.ext he
    unfold sourcedLabel
    rw [hq]

/-- Actual injection law, using an arbitrary fixed embedding and the whole
uniform permutation group as its relabeling space. -/
def injectionMass (h : Fintype.card I≤Fintype.card A) : (I → A) → ℝ :=
  uniformPush (fun π : Equiv.Perm A => fun i => π (embedByCard h i))

/-- At positive r the actual sampled key and occupied-key relabeling law.
The unused r=0 branch is assigned the injection law to keep normalization. -/
def keyRelabelMass (h : Fintype.card I≤Fintype.card A) (r : ℕ) : (I → A) → ℝ :=
  if r=0 then injectionMass h else
    uniformPush (fun a : (I → Fin r) × Equiv.Perm A => sourcedLabel h a.1 a.2)

theorem injection_mass_total (h : Fintype.card I≤Fintype.card A) :
    (∀ x,0 ≤ injectionMass h x) ∧ (∑ x,injectionMass h x=1) := by
  classical
  letI : Nonempty (Equiv.Perm A) := ⟨Equiv.refl A⟩
  exact ⟨uniform_push_nonneg _,uniform_push_total _⟩

theorem key_relabel_mass_total (h : Fintype.card I≤Fintype.card A) (r : ℕ) :
    (∀ x,0≤keyRelabelMass h r x) ∧ (∑ x,keyRelabelMass h r x=1) := by
  classical
  by_cases hr : r=0
  · simp only [keyRelabelMass,if_pos hr]
    exact injection_mass_total h
  · letI : Nonempty (Fin r) := ⟨⟨0,Nat.pos_of_ne_zero hr⟩⟩
    letI : Nonempty (Equiv.Perm A) := ⟨Equiv.refl A⟩
    simp only [keyRelabelMass,if_neg hr]
    exact ⟨uniform_push_nonneg _,uniform_push_total _⟩

end
end Nightfall.GEv6.InjectionLaw
