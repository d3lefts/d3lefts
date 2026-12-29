import VolumeII.Reduction
/-! The exact rank identity in cardinal form. Both sides are finite ternary images.
The parametrization is by an unconstrained leading block and the actual range of K. -/
noncomputable section
namespace VolumeII.Arrival
open Plant Finset Deadline
open scoped Classical
def centers (h : Pattern) (n : ℕ) (z : State) (i : Fin (n+1)) := readout h z i.val
def tailK (h : Pattern) (n : ℕ) (x : Input) (q : Ico 78 n) := K h x q.val
abbrev Header := T × (J → T)
def headK (h : Pattern) (z : State) : Header :=
  (z.c,fun j => z.s j + K h (initial z) j.val)
abbrev Output (h : Pattern) (n : ℕ) := ↥(Set.range (centers h n))
abbrev Tail (h : Pattern) (n : ℕ) := ↥(Set.range (tailK h n))
def signature (h : Pattern) (n : ℕ) (z : State) : Header × Tail h n :=
  (headK h z, Set.rangeFactorization (tailK h n) (initial z))

theorem characterize (h : Pattern) (n : ℕ) (hn : 78 ≤ n) (z w : State) :
    centers h n z = centers h n w ↔ signature h n z = signature h n w := by
  have ee : centers h n z = centers h n w ↔ agree h z w n :=
    ⟨fun a i l => congrFun a ⟨i,by omega⟩, fun a => funext fun i => a _ (by omega)⟩
  rw [ee]
  constructor
  · intro a
    have eq (q : ℕ) (l : q < n) :
        (0 : T) = (echo h z q - echo h w q) + (K h (initial z) q - K h (initial w) q) := by
      have g := comparison (h:=h) (z:=z) (w:=w) (q:=q) (fun i d => a i (by omega))
      rwa [emit_same a q l,sub_self] at g
    refine Prod.ext (Prod.ext (a 0 (by omega)) (funext ?_)) (Subtype.ext (funext ?_))
    · intro j
      have t := j.val_lt
      have f := eq j.val (by omega)
      simp only [echo,ite_eq_left t,ZMod.natCast_zmod_val] at f
      change z.s j + K h (initial z) j.val = w.s j + K h (initial w) j.val
      linear_combination -f
    · rintro ⟨q,l⟩
      obtain ⟨d,r⟩ := mem_Ico.mp l
      have g := eq q r
      simp only [echo,ite_eq_right (not_lt.mpr d),emit_same a (q-78) (by omega),sub_self,zero_add] at g
      exact sub_eq_zero.mp g.symm
  · intro eq
    have c : z.c = w.c := congrArg (fun p => p.1.1) eq
    have b : headK h z = headK h w := congrArg Prod.fst eq
    have k : tailK h n (initial z) = tailK h n (initial w) := congrArg (fun p => p.2.val) eq
    intro i l
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => exact c
      | succ i =>
        have a : agree h z w i := by
          intro j m
          exact ih j (by omega) (by omega)
        rw [emission,emission,a i le_rfl]
        apply congrArg
        apply sub_eq_zero.mp
        rw [comparison a]
        by_cases t : i < 78
        · have g := congrFun (congrArg Prod.snd b) (i:J)
          have f : (i:J).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt t]
          simp only [headK,f] at g
          simp only [echo,ite_eq_left t]
          linear_combination g
        · have g : K h (initial z) i = K h (initial w) i :=
            congrFun k ⟨i,mem_Ico.mpr ⟨by omega,by omega⟩⟩
          simp only [echo,ite_eq_right t,emit_same a (i-78) (by omega),g,sub_self,add_zero]

theorem signature_onto (h : Pattern) (n : ℕ) : Function.Surjective (signature h n) := by
  rintro ⟨⟨c,d⟩,⟨_,⟨x,rfl⟩⟩⟩
  refine ⟨⟨c,fun j => d j - K h x j.val,fun j => (x j).1,fun j => (x j).2⟩,?_⟩
  refine Prod.ext (Prod.ext rfl (funext ?_)) rfl
  intro j
  exact sub_add_cancel _ _

theorem rank_identity (h : Pattern) (n : ℕ) (hn : 78 ≤ n) :
    Fintype.card (Output h n) = 3^79 * Fintype.card (Tail h n) := by
  have count : Fintype.card (Header × Tail h n) = 3^79 * Fintype.card (Tail h n) := by
    simp [Header,T,J,ZMod.card]
  rw [←count]
  have eq (x y) : Set.rangeFactorization (centers h n) x = Set.rangeFactorization (centers h n) y ↔
      signature h n x = signature h n y :=
    (Subtype.ext_iff).trans (characterize h n hn x y)
  exact le_antisymm (minimum_symbols _ _ (show Function.Surjective (Set.rangeFactorization (centers h n)) from Set.rangeFactorization_surjective)
    (fun x y e => (eq x y).mpr e)) (minimum_symbols _ _ (signature_onto h n)
    (fun x y e => (eq x y).mp e))
end VolumeII.Arrival
