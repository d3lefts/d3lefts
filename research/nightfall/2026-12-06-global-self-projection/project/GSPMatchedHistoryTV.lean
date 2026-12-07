import GSPInstrumentEndpoints

namespace Nightfall.GSP.Instrument
open scoped BigOperators
noncomputable section

def matchedPath {A S O : Type} [Fintype S]
    (K : List (A × O) → Kernel A S O) (π : Policy A O) :
    (t : ℕ) → List (A × O) → S → Path A O t → ℝ
  | 0,_,_,_ => 1
  | t+1,past,x,h =>
    π past h.1.1 * ∑ y,K past h.1.1 x (y,h.1.2) *
      matchedPath K π t (past ++ [h.1]) y h.2

theorem matched_path_nonneg {A S O : Type} [Fintype A] [Fintype S] [Fintype O]
    (K : List (A × O) → Kernel A S O) (π : Policy A O) (hK : ∀ p, Lawful (K p)) (hπ : Causal π) :
    ∀ t past x h,0 ≤ matchedPath K π t past x h := by
  intro t
  induction t with
  | zero => intros; exact zero_le_one
  | succ t ih =>
    intro past x h
    exact mul_nonneg (hπ.1 _ _) (Finset.sum_nonneg fun y _ =>
      mul_nonneg ((hK past).1 _ _ _) (ih _ _ _))

theorem matched_path_total {A S O : Type} [Fintype A] [Fintype S] [Fintype O]
    (K : List (A × O) → Kernel A S O) (π : Policy A O) (hK : ∀ p, Lawful (K p)) (hπ : Causal π) :
    ∀ t past x,∑ h,matchedPath K π t past x h=1 := by
  intro t
  induction t with
  | zero =>
    intro past x
    change (∑ _ : Unit,(1:ℝ))=1
    simp
  | succ t ih =>
    intro past x
    rw [path_sum_succ]
    simp only [matchedPath]
    calc
      _ = ∑ a : A,π past a * (∑ o : O,∑ y : S,K past a x (y,o)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro o _
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum,ih]
        ring
      _ = 1 := by
        have hn : ∀ a, (∑ o : O,∑ y : S,K past a x (y,o))=1 := by
          intro a
          rw [Finset.sum_comm,←Fintype.sum_prod_type]
          exact (hK past).2 a x
        simp_rw [hn,mul_one]
        exact hπ.2 past

theorem matched_path_overlap {A S O : Type} [Fintype A] [Fintype S] [Fintype O]
    (K L : List (A × O) → Kernel A S O) (π : Policy A O) (ε : ℝ)
    (hK : ∀ p, Lawful (K p)) (hL : ∀ p, Lawful (L p)) (hπ : Causal π)
    (hε : ε≤1)
    (hstep : ∀ past a x,1-ε≤overlap (K past a x) (L past a x)) :
    ∀ t past x,(1-ε)^t≤overlap (matchedPath K π t past x) (matchedPath L π t past x) := by
  have hbase : 0≤1-ε := sub_nonneg.mpr hε
  intro t
  induction t with
  | zero =>
    intro past x
    change (1:ℝ)≤∑ _ : Unit,min 1 1
    simp
  | succ t ih =>
    intro past x
    unfold overlap
    rw [path_sum_succ]
    simp only [matchedPath]
    have hpoint : ∀ a o (w : Path A O t),
        π past a * (∑ y : S,min (K past a x (y,o)) (L past a x (y,o)) *
          min (matchedPath K π t (past ++ [(a,o)]) y w)
            (matchedPath L π t (past ++ [(a,o)]) y w)) ≤
        min (π past a * ∑ y,K past a x (y,o) * matchedPath K π t (past ++ [(a,o)]) y w)
            (π past a * ∑ y,L past a x (y,o) * matchedPath L π t (past ++ [(a,o)]) y w) := by
      intro a o w
      rw [min_scale (hπ.1 _ _)]
      apply mul_le_mul_of_nonneg_left _ (hπ.1 _ _)
      apply min_sum_lower
      · intro y
        exact (min_product_lower ((hK past).1 _ _ _) ((hL past).1 _ _ _)
          (matched_path_nonneg K π hK hπ _ _ _ _) (matched_path_nonneg L π hL hπ _ _ _ _)).trans (min_le_left _ _)
      · intro y
        exact (min_product_lower ((hK past).1 _ _ _) ((hL past).1 _ _ _)
          (matched_path_nonneg K π hK hπ _ _ _ _) (matched_path_nonneg L π hL hπ _ _ _ _)).trans (min_le_right _ _)
    have hsum : (∑ a : A,∑ o : O,∑ w : Path A O t,
        π past a * (∑ y : S,min (K past a x (y,o)) (L past a x (y,o)) *
          min (matchedPath K π t (past ++ [(a,o)]) y w)
            (matchedPath L π t (past ++ [(a,o)]) y w))) ≤
      ∑ a : A,∑ o : O,∑ w : Path A O t,
        min (π past a * ∑ y,K past a x (y,o) * matchedPath K π t (past ++ [(a,o)]) y w)
            (π past a * ∑ y,L past a x (y,o) * matchedPath L π t (past ++ [(a,o)]) y w) :=
      Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun o _=>Finset.sum_le_sum fun w _=>hpoint a o w
    apply le_trans _ hsum
    calc
      (1-ε)^(t+1) ≤ ∑ a : A,π past a * (overlap (K past a x) (L past a x) * (1-ε)^t) := by
        calc
          _ = ∑ a : A,π past a * ((1-ε)*(1-ε)^t) := by
            rw [← Finset.sum_mul,hπ.2 past,one_mul,pow_succ,mul_comm]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro a _
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hstep past a x) (pow_nonneg hbase _)) (hπ.1 _ _)
      _ = ∑ a : A,∑ o : O,π past a *
          (∑ y : S,min (K past a x (y,o)) (L past a x (y,o)) * (1-ε)^t) := by
        apply Finset.sum_congr rfl
        intro a _
        unfold overlap
        rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.sum_mul]
      _ ≤ ∑ a : A,∑ o : O,π past a *
          (∑ y : S,min (K past a x (y,o)) (L past a x (y,o)) *
            overlap (matchedPath K π t (past ++ [(a,o)]) y)
              (matchedPath L π t (past ++ [(a,o)]) y)) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro o _
        apply mul_le_mul_of_nonneg_left _ (hπ.1 _ _)
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (ih _ _) (le_min ((hK past).1 _ _ _) ((hL past).1 _ _ _))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro o _
        unfold overlap
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]

/-- Uniform matched-history one-step joint TV controls the full
transcript, even when both transition laws depend on the past. -/
theorem matched_history_tv {A S O : Type} [Fintype A] [Fintype S] [Fintype O]
    (K L : List (A × O) → Kernel A S O) (π : Policy A O) (ε : ℝ)
    (hK : ∀ p, Lawful (K p)) (hL : ∀ p, Lawful (L p))
    (hπ : Causal π) (hε : ε ≤ 1)
    (hs : ∀ past a x, tv (K past a x) (L past a x) ≤ ε) :
    ∀ t past x, tv (matchedPath K π t past x) (matchedPath L π t past x) ≤ 1-(1-ε)^t := by
  intro t past x
  rw [tv_eq_one_sub_overlap _ _ (matched_path_total K π hK hπ _ _ _)
    (matched_path_total L π hL hπ _ _ _)]
  have hstep (p : List (A × O)) (a : A) (x : S) :
      1-ε ≤ overlap (K p a x) (L p a x) := by
    have h := hs p a x
    rw [tv_eq_one_sub_overlap _ _ ((hK p).2 _ _) ((hL p).2 _ _)] at h
    linarith
  have h := matched_path_overlap K L π ε hK hL hπ hε hstep t past x
  linarith

end
end Nightfall.GSP.Instrument
