import VolumeII.Parity
import VolumeII.Plant
import Mathlib.Order.Interval.Finset.Nat
/-! Chapter 18. Lower bound in the arrival model. The symbol at a
given time may be any function of the active branch pairs. This allows
arbitrary coefficients, even nonlinear processing within the row. -/
namespace VolumeII.Deadline
open Finset Parity
abbrev Branch := Fin 78
abbrev Wiring := Branch → Mask
abbrev Plan := Label → Finset ℕ
abbrev Bit := ZMod 2
abbrev Trit := ZMod 3
abbrev Input := Branch → Trit × Trit
def A : Mask := {0,1,2,3,4}
def B : Mask := {0,1,5,6,7}
def C : Mask := {3,4,5,6,7}
def loc (i : Label) : Branch := if i.val < 5 then 0 else 1
def witness (i : Label) : Mask := insert i (if i.val < 5 then A else B)ᶜ

structure Layout (E : Wiring) : Prop where
  first : E 0 = A
  second : E 1 = B
  third : E 2 = C

def paid (w : Plan) := ∑ i, (w i).card
def coeff (w : Plan) (e : Mask) (t : ℕ) (i : Label) : Bit :=
  if i ∈ e ∧ t ∈ w i then 1 else 0
def reaches (w : Plan) (E : Wiring) (s : Mask) (q : ℕ) (j : Branch) :=
  j.val ≤ q ∧ (∑ i ∈ s, coeff w (E j) (q-j.val) i) ≠ 0

def FitsRows (w : Plan) (E : Wiring) (T : ℕ) (s : Mask) :=
  ∃ K : Input → ℕ → Trit,
   (∀ x y, (∀ q ∈ Ico 78 T, K x q = K y q) → x = y) ∧
   ∀ x y q, (∀ j, reaches w E s q j → x j = y j) → K x q = K y q

def Fixed (w : Plan) (E : Wiring) (T : ℕ) :=
  ∀ s : Mask, 4 ≤ s.card → FitsRows w E T s

variable {w : Plan} {E : Wiring} {T : ℕ} {s : Mask}
theorem row_budget (h : FitsRows w E T s) (d : ℕ) (_hd : 78 ≤ d)
    (silent : ∀ q, 78 ≤ q → q < d → ∀ j, ¬ reaches w E s q j) : 156+d ≤ T := by
  obtain ⟨K,inj,dep⟩ := h
  let f : Input → (Ico d T → Trit) := fun x q => K x q
  have g : Function.Injective f := by
    intro x y e
    apply inj
    intro q hq
    obtain ⟨a,b⟩ := mem_Ico.mp hq
    by_cases z : d ≤ q
    · exact congrFun e ⟨q,mem_Ico.mpr ⟨z,b⟩⟩
    · exact dep _ _ q fun j r => (silent q a (by omega) j r).elim
  have l := Fintype.card_le_of_injective _ g
  simp only [Input,Branch,Trit,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    ZMod.card,Fintype.card_coe,Nat.card_Ico] at l
  have a : 156 ≤ T-d := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    ((show (3:ℕ)^156 = (3*3)^78 by decide).le.trans l)
  omega

theorem passive_lower (h : FitsRows w E T s) : 234 ≤ T :=
  row_budget h 78 le_rfl (by intro q l n;omega)

theorem private_outage (e : Layout E) (i : Label) :
    4 ≤ (witness i).card ∧ ∀ j ∈ witness i, j ∈ E (loc i) → j = i := by
  constructor
  · exact (show ∀ a, 4 ≤ (witness a).card by decide) i
  · intro j h hj
    have a : E (loc i) = if i.val < 5 then A else B := by
      unfold loc;split <;> simp [e.first,e.second]
    rw [a] at hj
    exact (mem_insert.mp h).resolve_right (fun n => mem_compl.mp n hj)

def usable (w : Plan) (i : Label) :=
  (w i).filter fun t => 78 ≤ t+(loc i).val

theorem two_uses (h : Fixed w E T) (e : Layout E) (i : Label) : 2 ≤ (usable w i).card := by
  obtain ⟨l,alone⟩ := private_outage e i
  obtain ⟨K,inj,dep⟩ := h _ l
  let seed : Trit × Trit → Input := fun v j => if j = loc i then v else (0,0)
  let read : Trit × Trit → (usable w i → Trit) := fun v t => K (seed v) (t.val+(loc i).val)
  have g : Function.Injective read := by
    intro x y eq
    have f : seed x = seed y := by
      apply inj
      intro q hq
      by_cases use : q-(loc i).val ∈ usable w i ∧ (loc i).val ≤ q
      · have c := congrFun eq ⟨q-(loc i).val,use.1⟩
        simpa [read,Nat.sub_add_cancel use.2] using c
      · apply dep
        intro j a
        by_cases jx : j = loc i
        · subst j
          obtain ⟨jq,nonzero⟩ := a
          have tick : q-(loc i).val ∈ w i := by
            by_contra n
            apply nonzero
            apply sum_eq_zero
            intro k mk
            unfold coeff
            split
            next a => exact (n ((alone k mk a.1) ▸ a.2)).elim
            next => rfl
          exact (use ⟨mem_filter.mpr ⟨tick,by rw [Nat.sub_add_cancel jq];exact (mem_Ico.mp hq).1⟩,jq⟩).elim
        · simp [seed,jx]
    simpa [seed] using congrFun f (loc i)
  have b := Fintype.card_le_of_injective _ g
  simp only [Trit,Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_coe] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp b

theorem simple (h : Fixed w E T) (e : Layout E) (i : Label) (k : (w i).card ≤ 2)
    (t : ℕ) (a : t ∈ w i) : 78 ≤ t+(loc i).val := by
  have eq := eq_of_subset_of_card_le (show usable w i ⊆ w i from filter_subset ..)
    (k.trans (two_uses h e i))
  exact (mem_filter.mp (show t ∈ usable w i by rw [eq];exact a)).2

theorem charge (h : Fixed w E T) (e : Layout E) :
    16 ≤ paid w ∧ ∀ i, 2 ≤ (w i).card := by
  have c (i) := (two_uses h e i).trans (card_le_card (filter_subset ..))
  exact ⟨by simpa [paid,Label] using sum_le_sum (s:=univ) (fun i _ => c i),c⟩
end VolumeII.Deadline
