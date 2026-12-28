import Std
/- Auxiliary core proofs for the price theorem. The combinatorial and matrix
   hypotheses are established separately by exact finite computations. -/
namespace NightfallPrice
def bound (q : Nat) : Nat :=
  if q ≤ 6 then 3*q
  else if q ≤ 9 then 5*q-10
  else if q ≤ 20 then 9*q-48
  else if q = 21 then 159 else 177

theorem capacity (q a b j u : Nat)
    (maxima : a ≤ 18) (bare : b ≤ 6)
    (rectangle : 9*q ≤ 3*(a+b) + j)
    (crossing : 36*q ≤ 12*a + 10*j)
    (four : q = 7 → a = 18 → b = 2 → j ≠ 4)
    (ordinary : 9*q ≤ a+b+j-u+48)
    (dark21 : q = 21 → 18 ≤ u)
    (dark22 : q = 22 → 27 ≤ u)
    (part : u ≤ j) (limit : q ≤ 22) :
    bound q ≤ a+b+j := by
  unfold bound
  repeat' first | split | omega

theorem catastrophe (q h : Nat) (need : q ≤ h) (available : h ≤ 22)
    (impossible : 22 < q) : False := by omega

theorem hit_three (a b c d k : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1)
    (positive : 1 ≤ k) (atMost : k ≤ 2)
    (x : k ≤ a+b+c) (y : k ≤ a+b+d)
    (z : k ≤ a+c+d) (w : k ≤ b+c+d) :
    k+1 ≤ a+b+c+d := by omega

theorem overlap (h s t : Nat) :
    h ≤ s + 2*t ↔ ∃ e a b : Nat, e ≤ s ∧ a ≤ t ∧ b ≤ t ∧ h = e+a+b := by
  constructor
  · intro hh
    refine ⟨min h s, min (h-s) t, h-s-t, ?_⟩
    omega
  · rintro ⟨e,a,b,he,ha,hb,hc⟩
    omega

theorem scalar_conflict (u v d e : Int)
    (x : u - d ≤ e) (y : d - v ≤ e) : u-v ≤ 2*e := by omega

theorem lower_gap : 9*3246348288 > 4*72*(101430080:Nat) := by decide

#print axioms capacity
#print axioms catastrophe
#print axioms hit_three
#print axioms overlap
#print axioms scalar_conflict
#print axioms lower_gap
end NightfallPrice
