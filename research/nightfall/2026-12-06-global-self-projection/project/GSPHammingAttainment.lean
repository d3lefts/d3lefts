import GSPStarPrediction
import GSPHammingEndpoint

namespace Nightfall.GSP.StarPrediction
open scoped BigOperators
noncomputable section
abbrev Bit := ZMod 2
abbrev Vector (n : ℕ) := Fin n → Bit
variable {J : Type} [Fintype J] [DecidableEq J]

def prefixEncoder (n b : ℕ) (hb : b≤n) (v : Vector n) : Vector b :=
  fun i=>v ⟨i.val,lt_of_lt_of_le i.isLt hb⟩

def prefixDecoder (n b : ℕ) (c : Vector n) (m : J → Vector b) : Vector n :=
  fun i=>if hi : i.val<b then c i+∑ j,m j ⟨i.val,hi⟩ else c i

def coordinateError (n b : ℕ) (hb : b≤n) (i : Fin n) : ℝ :=
  (∑ c : Vector n,∑ a : J → Vector n,
    if prefixDecoder n b c (fun j=>prefixEncoder n b hb (a j)) i ≠
      c i+∑ j,a j i then (1:ℝ) else 0) /
    ((Fintype.card (Vector n):ℝ)*Fintype.card (J→Vector n))

/-- The missing part of the predictor is a genuine fair parity, even
with every other branch fixed. The proof pairs each branch tuple with
its translate by one bit of one branch. -/
theorem tail_parity_half (j : J) (n : ℕ) (i : Fin n) :
    (∑ a : J → Vector n,if (∑ l,a l i)≠0 then (1:ℝ) else 0)=
      (Fintype.card (J→Vector n):ℝ)/2 := by
  classical
  let v : J→Vector n := fun l k=>if l=j ∧ k=i then 1 else 0
  have hv : (∑ l,v l i)=1 := by
    simp [v]
  let f : (J→Vector n)→ℝ := fun a=>if (∑ l,a l i)≠0 then 1 else 0
  have hflip (a : J→Vector n) : f (a+v)=1-f a := by
    have he : (∑ l,(a+v) l i)=(∑ l,a l i)+1 := by
      simp only [Pi.add_apply,Finset.sum_add_distrib,hv]
    unfold f
    rw [he]
    have hu : ∀ u : Bit,u=0 ∨ u=1 := by decide
    rcases hu (∑ l,a l i) with h0|h1
    · rw [h0]
      norm_num
    · rw [h1]
      have hh : (1:Bit)+1=0 := by decide
      simp [hh]
  have hs : (∑ a,f (a+v))=∑ a,f a :=
    Equiv.sum_comp (Equiv.addRight v) f
  simp_rw [hflip] at hs
  rw [Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  change (∑ a,f a)=(Fintype.card (J→Vector n):ℝ)/2
  linarith

theorem prefix_coordinate_error (j : J) (n b : ℕ) (hb : b≤n) (i : Fin n) :
    coordinateError (J:=J) n b hb i=if i.val<b then 0 else (1:ℝ)/2 := by
  classical
  unfold coordinateError
  by_cases hi : i.val<b
  · have h (c : Vector n) (a : J→Vector n) :
        prefixDecoder n b c (fun j=>prefixEncoder n b hb (a j)) i =
          c i+∑ j,a j i := by
      simp only [prefixDecoder,dif_pos hi,prefixEncoder]
    simp [hi,h]
  · have h (c : Vector n) (a : J→Vector n) :
        prefixDecoder n b c (fun j=>prefixEncoder n b hb (a j)) i ≠
          c i+∑ j,a j i ↔ (∑ j,a j i)≠0 := by
      simp only [prefixDecoder,dif_neg hi,ne_eq]
      constructor
      · intro h hz
        apply h
        rw [hz,add_zero]
      · intro h he
        apply h
        exact add_left_cancel (show c i+(∑ j,a j i)=c i+0 by rw [←he,add_zero])
    simp_rw [h,tail_parity_half j n i]
    simp only [hi,if_false,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hN : (Fintype.card (Vector n):ℝ)≠0 := by positivity
    have hJ : (Fintype.card (J→Vector n):ℝ)≠0 := by positivity
    field_simp

/-- Exact attainment of D=(n-b)/(2n) by the actual first-b-coordinate
encoding at every branch and the full center, for every finite nonempty
branch set. The result uses the actual normalized full-product law. -/
theorem hamming_prefix_attainment_55 (j : J) (n b : ℕ) (hn : 0<n) (hb : b≤n) :
    (∑ i : Fin n,coordinateError (J:=J) n b hb i)/(n:ℝ)=
      ((n-b:ℕ):ℝ)/(2*(n:ℝ)) := by
  classical
  simp_rw [prefix_coordinate_error j n b hb]
  let e : Fin b ⊕ Fin (n-b) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hb))
  have hsum : (∑ i : Fin n,if i.val<b then (0:ℝ) else 1/2)=
      ((n-b:ℕ):ℝ)/2 := by
    rw [←Equiv.sum_comp e]
    rw [Fintype.sum_sum_type]
    have hleft : ∀ i : Fin b,(e (.inl i)).val<b := by
      intro i
      simpa [e,finSumFinEquiv,finCongr] using i.isLt
    have hright : ∀ i : Fin (n-b),¬(e (.inr i)).val<b := by
      intro i
      change ¬b+i.val<b
      omega
    simp only [hleft,hright,if_true,if_false,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_zero,zero_add,mul_one_div]
  rw [hsum]
  ring

end
end Nightfall.GSP.StarPrediction
