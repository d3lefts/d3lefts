import GSPInstrumentStatements

namespace Nightfall.GSP.Instrument
open scoped BigOperators
open Nightfall.GEv6
noncomputable section

theorem exact_instrument_claim : ExactInstrumentClaim := by
  classical
  intro A S R O _ _ _ e K L
  constructor
  · intro h π f past w
    induction w generalizing past with
    | nil => intro x; rfl
    | cons ao w ih =>
      rcases ao with ⟨a,o⟩
      intro x
      simp only [historyLaw,ih]
      congr 1
      rw [← Nightfall.GSP.ProductKernel.push_expectation e
        (fun y => K a x (y,o)) (fun r => historyLaw L π f (past ++ [(a,o)]) w r)]
      apply Finset.sum_congr rfl
      intro r _
      rw [← jointPush,h a x r o]
  · intro h a x r o
    let f : R → ℝ := fun z => if z=r then 1 else 0
    let π : Policy A O := fun _ _=>1
    have hh := h π f [] [(a,o)] x
    simp only [historyLaw,π,one_mul] at hh
    change (∑ y,K a x (y,o) * f (e y)) =
      (∑ z,L a (e x) (z,o) * f z) at hh
    have hleft : (∑ y,K a x (y,o)*f (e y))=jointPush e K a x r o := by
      unfold jointPush sliceMass
      apply Finset.sum_congr rfl
      intro y _
      simp [f,mul_ite]
    have hright : (∑ z,L a (e x) (z,o)*f z)=L a (e x) (r,o) := by
      simp [f,mul_ite]
    rwa [hleft,hright] at hh

/-- Nonnegative masses, even before proving normalization. -/
theorem path_nonneg {A S O : Type} [Fintype A] [Fintype S] [Fintype O]
    (K : Kernel A S O) (π : Policy A O) (hK : Lawful K) (hπ : Causal π) :
    ∀ t past x h,0≤pathLaw K π t past x h := by
  intro t
  induction t with
  | zero => intros; exact zero_le_one
  | succ t ih =>
    intro past x h
    exact mul_nonneg (hπ.1 _ _) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (hK.1 _ _ _) (ih _ _ _))

/-- Explicit sum decomposition of the path type, avoiding any
identification of an arbitrary infinite history space with a finite one. -/
theorem path_sum_succ {A O : Type} [Fintype A] [Fintype O] (t : ℕ)
    (f : Path A O (t+1) → ℝ) :
    (∑ h,f h)=∑ a : A,∑ o : O,∑ w : Path A O t,f ((a,o),w) := by
  change (∑ h : (A × O) × Path A O t,f h)=_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]

theorem path_total {A S O : Type} [Fintype A] [Fintype S] [Fintype O]
    (K : Kernel A S O) (π : Policy A O) (hK : Lawful K) (hπ : Causal π) :
    ∀ t past x,∑ h,pathLaw K π t past x h=1 := by
  intro t
  induction t with
  | zero =>
    intro past x
    change (∑ _ : Unit,(1:ℝ))=1
    simp
  | succ t ih =>
    intro past x
    rw [path_sum_succ]
    simp only [pathLaw]
    calc
      _ = ∑ a : A,π past a * (∑ o : O,∑ y : S,K a x (y,o)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro o _
        rw [← Finset.mul_sum,Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum,ih]
        ring
      _ = 1 := by
        have hn : ∀ a, (∑ o : O,∑ y : S,K a x (y,o))=1 := by
          intro a
          rw [Finset.sum_comm,←Fintype.sum_prod_type]
          exact hK.2 a x
        simp_rw [hn,mul_one]
        exact hπ.2 past

theorem tv_eq_one_sub_overlap {T : Type} [Fintype T] (p q : T → ℝ)
    (hp : ∑ x,p x=1) (hq : ∑ x,q x=1) : tv p q=1-overlap p q := by
  unfold tv overlap
  have hm : ∀ x,|p x-q x|=p x+q x-2*min (p x) (q x) := by
    intro x
    rcases le_total (p x) (q x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [hm]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hp,hq]
  ring

/-- Pointwise common submass bounds the overlap after marginalizing. -/
theorem min_sum_lower {T : Type} [Fintype T] (p q r : T → ℝ)
    (hp : ∀ x,r x≤p x) (hq : ∀ x,r x≤q x) :
    (∑ x,r x)≤min (∑ x,p x) (∑ x,q x) :=
  le_min (Finset.sum_le_sum fun x _=>hp x) (Finset.sum_le_sum fun x _=>hq x)

theorem min_product_lower {a b c d : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hd : 0≤d) :
    min a b * min c d ≤ min (a*c) (b*d) := by
  apply le_min
  · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hc hd) ha
  · exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hc hd) hb

theorem min_scale {a b c : ℝ} (hc : 0≤c) :
    min (c*a) (c*b)=c*min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h hc)]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h hc)]

/-- Inductively retain the common transition mass and common future
path mass. This is a direct finite proof of the coupling bound; no
coupling-existence or total-variation axiom is assumed. -/
theorem path_overlap_lower {A S O : Type} [Fintype A] [Fintype S] [Fintype O]
    (K L : Kernel A S O) (π : Policy A O) (ε : ℝ)
    (hK : Lawful K) (hL : Lawful L) (hπ : Causal π)
    (hε : ε≤1)
    (hstep : ∀ a x,1-ε≤overlap (K a x) (L a x)) :
    ∀ t past x,(1-ε)^t≤overlap (pathLaw K π t past x) (pathLaw L π t past x) := by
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
    simp only [pathLaw]
    have hpoint : ∀ a o (w : Path A O t),
        π past a * (∑ y : S,min (K a x (y,o)) (L a x (y,o)) *
          min (pathLaw K π t (past ++ [(a,o)]) y w)
            (pathLaw L π t (past ++ [(a,o)]) y w)) ≤
        min (π past a * ∑ y,K a x (y,o) * pathLaw K π t (past ++ [(a,o)]) y w)
            (π past a * ∑ y,L a x (y,o) * pathLaw L π t (past ++ [(a,o)]) y w) := by
      intro a o w
      rw [min_scale (hπ.1 _ _)]
      apply mul_le_mul_of_nonneg_left _ (hπ.1 _ _)
      apply min_sum_lower
      · intro y
        exact (min_product_lower (hK.1 _ _ _) (hL.1 _ _ _)
          (path_nonneg K π hK hπ _ _ _ _) (path_nonneg L π hL hπ _ _ _ _)).trans (min_le_left _ _)
      · intro y
        exact (min_product_lower (hK.1 _ _ _) (hL.1 _ _ _)
          (path_nonneg K π hK hπ _ _ _ _) (path_nonneg L π hL hπ _ _ _ _)).trans (min_le_right _ _)
    have hsum : (∑ a : A,∑ o : O,∑ w : Path A O t,
        π past a * (∑ y : S,min (K a x (y,o)) (L a x (y,o)) *
          min (pathLaw K π t (past ++ [(a,o)]) y w)
            (pathLaw L π t (past ++ [(a,o)]) y w))) ≤
      ∑ a : A,∑ o : O,∑ w : Path A O t,
        min (π past a * ∑ y,K a x (y,o) * pathLaw K π t (past ++ [(a,o)]) y w)
            (π past a * ∑ y,L a x (y,o) * pathLaw L π t (past ++ [(a,o)]) y w) :=
      Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun o _=>Finset.sum_le_sum fun w _=>hpoint a o w
    apply le_trans _ hsum
    calc
      (1-ε)^(t+1) ≤ ∑ a : A,π past a * (overlap (K a x) (L a x) * (1-ε)^t) := by
        calc
          _ = ∑ a : A,π past a * ((1-ε)*(1-ε)^t) := by
            rw [← Finset.sum_mul,hπ.2 past,one_mul,pow_succ,mul_comm]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro a _
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hstep a x) (pow_nonneg hbase _)) (hπ.1 _ _)
      _ = ∑ a : A,∑ o : O,π past a *
          (∑ y : S,min (K a x (y,o)) (L a x (y,o)) * (1-ε)^t) := by
        apply Finset.sum_congr rfl
        intro a _
        unfold overlap
        rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.sum_mul]
      _ ≤ ∑ a : A,∑ o : O,π past a *
          (∑ y : S,min (K a x (y,o)) (L a x (y,o)) *
            overlap (pathLaw K π t (past ++ [(a,o)]) y)
              (pathLaw L π t (past ++ [(a,o)]) y)) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro o _
        apply mul_le_mul_of_nonneg_left _ (hπ.1 _ _)
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (ih _ _) (le_min (hK.1 _ _ _) (hL.1 _ _ _))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro o _
        unfold overlap
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]

theorem adaptive_tv_claim : AdaptiveTVClaim := by
  intro A S O _ _ _ K L π ε hK hL hπ hε0 hε1 hs t past x
  rw [tv_eq_one_sub_overlap _ _ (path_total K π hK hπ _ _ _) (path_total L π hL hπ _ _ _)]
  have hstep : ∀ a x,1-ε≤overlap (K a x) (L a x) := by
    intro a x
    have h := hs a x
    rw [tv_eq_one_sub_overlap _ _ (hK.2 _ _) (hL.2 _ _)] at h
    linarith
  have h := path_overlap_lower K L π ε hK hL hπ hε1 hstep t past x
  linarith

end
end Nightfall.GSP.Instrument
