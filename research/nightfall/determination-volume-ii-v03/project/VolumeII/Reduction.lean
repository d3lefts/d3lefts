import VolumeII.Arrival
namespace VolumeII.Arrival
open Plant Finset Deadline
def reduced (h : Pattern) (n : ℕ) :=
  ∀ x y, (∀ q ∈ Ico 78 n, K h x q = K h y q) → x = y
def lossless (h : Pattern) (n : ℕ) := ∀ z w, agree h z w n → z = w

def prepared (h : Pattern) (x : Input) : State :=
  ⟨0,fun j => -K h x j.val,fun j => (x j).1,fun j => (x j).2⟩
theorem first_cancelled (h : Pattern) (x : Input) : initial (prepared h x) = x := rfl

theorem match_records (h : Pattern) (n : ℕ) (x y : Input)
    (r : ∀ q ∈ Ico 78 n, K h x q = K h y q) :
    agree h (prepared h x) (prepared h y) n := by
  induction n with
  | zero =>
    intro i l
    rw [show i = 0 by omega]; rfl
  | succ n ih =>
    have a := ih (fun q m => r q (mem_Ico.mpr ⟨(mem_Ico.mp m).1,by have := (mem_Ico.mp m).2;omega⟩))
    have f := comparison a
    rw [first_cancelled,first_cancelled] at f
    have e : emit h (prepared h x) n = emit h (prepared h y) n := by
      apply sub_eq_zero.mp
      rw [f]
      by_cases t : n < 78
      · have b : (n : J).val = n := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt t]
        simp only [echo,ite_eq_left t,prepared,b]
        abel
      · have g := emit_same a (n-78) (by omega)
        rw [r n (mem_Ico.mpr ⟨by omega,by omega⟩),echo,echo,ite_eq_right t,ite_eq_right t,g]
        abel
    intro i l
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · rw [emission,emission,a n le_rfl,e]
    · exact a i (by omega)

theorem reduction (h : Pattern) (n : ℕ) (hn : 78 ≤ n) :
    lossless h n ↔ reduced h n := by
  constructor
  · intro full x y f
    exact congrArg initial (full _ _ (match_records h n x y f))
  · intro inj z w a
    have eq (q : ℕ) (l : q < n) := comparison (h:=h) (z:=z) (w:=w) (q:=q)
      (fun i d => a i (by omega))
    have p : initial z = initial w := by
      apply inj
      intro q m
      obtain ⟨k,l⟩ := mem_Ico.mp m
      have e := eq q l
      have b := emit_same a (q-78) (by omega)
      simp only [emit_same a q l,echo,ite_eq_right (not_lt.mpr k),b,sub_self,zero_add] at e
      exact sub_eq_zero.mp e.symm
    have s : z.s = w.s := by
      funext j
      have t := j.val_lt
      have m : j.val < n := by omega
      have f := eq j.val m
      simp only [emit_same a _ m,p,sub_self,add_zero,echo,ite_eq_left t,ZMod.natCast_zmod_val] at f
      exact sub_eq_zero.mp f.symm
    have c : z.c = w.c := a 0 (by omega)
    have x : z.x = w.x := funext fun j => congrArg Prod.fst (congrFun p j)
    have y : z.y = w.y := funext fun j => congrArg Prod.snd (congrFun p j)
    cases z;cases w
    simp only [State.mk.injEq]; exact ⟨c,s,x,y⟩

theorem local_pair (h : Pattern) (v w : Input) (j : J) (n : ℕ) (e : v j = w j) :
    homogeneous h v j n = homogeneous h w j n := by
  induction n with
  | zero => simp [homogeneous,e]
  | succ n ih => simp [homogeneous,e,ih]

def mask (w : Plan) (s : Parity.Mask) : Pattern :=
  fun t j => decide ((∑ i ∈ s, coeff w (Network.contacts j) t i) ≠ 0)

theorem supported {n : ℕ} {w : Plan} {s : Parity.Mask} (h : reduced (mask w s) n) :
    FitsRows w Network.contacts n s := by
  refine ⟨K (mask w s),h,?_⟩
  intro x y q hx
  unfold K sumTo
  apply sum_congr rfl
  intro j m
  have l := mem_range.mp m
  have b : j < 78 := lt_of_lt_of_le l (min_le_left ..)
  have c : j ≤ q := Nat.le_of_lt_succ (lt_of_lt_of_le l (min_le_right ..))
  have d : (j:J).val = j := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt b]
  unfold impulse
  split
  next a =>
    apply local_pair
    apply hx
    unfold reaches
    have dd : Fin.val (n:=78) (j:J) = j := d
    rw [dd]
    exact ⟨c,of_decide_eq_true a⟩
  next => rfl

theorem full_rows {n : ℕ} {w : Plan} {s : Parity.Mask} (h : lossless (mask w s) n) :
    FitsRows w Network.contacts n s :=
  supported (fun x y g => congrArg initial (h _ _ (match_records _ n x y g)))

theorem physical_fixed_lower (n calls : ℕ) (w : Plan) (charge : paid w ≤ calls)
    (h : ∀ s : Parity.Mask, 4 ≤ s.card → lossless (mask w s) n) :
    16 ≤ calls ∧ 252 ≤ calls+n :=
  Network.deadline252 (fun s e => full_rows (h s e)) charge
end VolumeII.Arrival
