import CausalObservationOscillation

/-! Actual finite-chain envelope bounds, Proposition 6.1.
Weights are full rows on the original product. Only their singleton
consequences at the two common corners are used. -/
namespace Nightfall.CausalObservation
open Finset
variable {ι α : Type} [Fintype ι] [DecidableEq ι]
  [LinearOrder α] [OrderBot α] [OrderTop α]

def FullRows (g : (ι → α) → ℝ) (w : (ι → α) → ι → ℝ) (K : ℝ) : Prop :=
  (∀ x i, 0 ≤ w x i) ∧ (∀ x, ∑ i, w x i ≤ K) ∧
  ∀ x y, |g x-g y| ≤ ∑ i, if x i ≠ y i then w x i else 0

def DecreasingDifferences (g : (ι → α) → ℝ) : Prop :=
  ∀ (i : ι) (x y : ι → α) (a b : α),
    (∀ j, j ≠ i → x j ≤ y j) → a ≤ b →
    g (Function.update y i b)-g (Function.update y i a) ≤
      g (Function.update x i b)-g (Function.update x i a)

theorem fullRow_singleton (g : (ι → α) → ℝ) (w : (ι → α) → ι → ℝ)
    (K : ℝ) (h : FullRows g w K) (x : ι → α) (i : ι) (a : α) :
    |g x-g (Function.update x i a)| ≤ w x i := by
  classical
  have hs := h.2.2 x (Function.update x i a)
  have he : (∑ j, if x j ≠ Function.update x i a j then w x j else 0) =
      (if x i ≠ a then w x i else 0) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  rw [he] at hs
  split_ifs at hs with hn
  · exact hs
  · exact hs.trans (h.1 x i)

theorem corner_slice_bound (g : (ι → α) → ℝ) (w : (ι → α) → ι → ℝ)
    (K : ℝ) (h : FullRows g w K) (x : ι → α) (i : ι) (a b : α) :
    |g (Function.update x i b)-g (Function.update x i a)| ≤ 2*w x i := by
  have ha := fullRow_singleton g w K h x i a
  have hb := fullRow_singleton g w K h x i b
  rw [abs_sub_comm] at hb
  calc
    _ = |(g (Function.update x i b)-g x)+(g x-g (Function.update x i a))| := by congr 1 <;> ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [ha,hb])

theorem envelope_ordered_updates (g : (ι → α) → ℝ) (D : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i)
    (h : ∀ (i : ι) (x : ι → α) (a b : α), a ≤ b →
      |g (Function.update x i b)-g (Function.update x i a)| ≤ D i) :
    Envelope g D := by
  refine ⟨hD,?_⟩
  intro i x a
  have hx : Function.update x i (x i) = x := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  rcases le_total (x i) a with ha | ha
  · have hh := h i x (x i) a ha
    rw [hx,abs_sub_comm] at hh
    exact hh
  · have hh := h i x a (x i) ha
    rwa [hx] at hh

theorem diminishing_corner_sandwich (g : (ι → α) → ℝ)
    (hd : DecreasingDifferences g) (i : ι) (x : ι → α) (a b : α) (hab : a ≤ b) :
    g (Function.update (fun _ => ⊤) i b)-g (Function.update (fun _ => ⊤) i a) ≤
        g (Function.update x i b)-g (Function.update x i a) ∧
    g (Function.update x i b)-g (Function.update x i a) ≤
        g (Function.update (fun _ => ⊥) i b)-g (Function.update (fun _ => ⊥) i a) :=
  ⟨hd i x (fun _ => ⊤) a b (fun _ _ => le_top) hab,
    hd i (fun _ => ⊥) x a b (fun _ _ => bot_le) hab⟩

/-- General finite chains: each corner slice range is at most twice its
anchored row charge, hence the sum of the two corner charges gives 4K. -/
theorem diminishing_chain_envelope (g : (ι → α) → ℝ)
    (w : (ι → α) → ι → ℝ) (K : ℝ)
    (hw : FullRows g w K) (hd : DecreasingDifferences g) :
    ∃ D : ι → ℝ, Envelope g D ∧ ∑ i, D i ≤ 4*K := by
  let D : ι → ℝ := fun i => 2*(w (fun _ => ⊥) i+w (fun _ => ⊤) i)
  refine ⟨D,envelope_ordered_updates g D (fun i => mul_nonneg (by norm_num) (add_nonneg (hw.1 _ i) (hw.1 _ i))) ?_,?_⟩
  · intro i x a b hab
    have hs := diminishing_corner_sandwich g hd i x a b hab
    have hlo := abs_le.mp (corner_slice_bound g w K hw (fun _ => ⊥) i a b)
    have hhi := abs_le.mp (corner_slice_bound g w K hw (fun _ => ⊤) i a b)
    apply abs_le.mpr
    dsimp [D]
    exact ⟨by linarith only [hs.1,hhi.1,hw.1 (fun _ => ⊥) i],
      by linarith only [hs.2,hlo.2,hw.1 (fun _ => ⊤) i]⟩
  · dsimp [D]
    rw [Finset.mul_sum,Finset.sum_add_distrib]
    linarith only [hw.2.1 (fun _ => ⊥),hw.2.1 (fun _ => ⊤)]

/-- Binary chains: an ordered nonzero increment joins the two endpoints.
At each corner one endpoint is the anchor, eliminating the factor two. -/
theorem diminishing_binary_envelope (g : (ι → α) → ℝ)
    (w : (ι → α) → ι → ℝ) (K : ℝ)
    (hw : FullRows g w K) (hd : DecreasingDifferences g)
    (hbinary : ∀ a : α, a = ⊥ ∨ a = ⊤) :
    ∃ D : ι → ℝ, Envelope g D ∧ ∑ i, D i ≤ 2*K := by
  let D : ι → ℝ := fun i => w (fun _ => ⊥) i+w (fun _ => ⊤) i
  refine ⟨D,envelope_ordered_updates g D (fun i => add_nonneg (hw.1 _ i) (hw.1 _ i)) ?_,?_⟩
  · intro i x a b hab
    by_cases he : a = b
    · subst b; simpa using (add_nonneg (hw.1 (fun _ => ⊥) i) (hw.1 (fun _ => ⊤) i))
    · have ha : a = ⊥ := (hbinary a).resolve_right (fun hh => he (le_antisymm hab (hh.symm ▸ le_top)))
      have hb : b = ⊤ := (hbinary b).resolve_left (fun hh => he (le_antisymm hab (ha.trans hh.symm ▸ le_rfl)))
      subst a
      subst b
      have hs := diminishing_corner_sandwich g hd i x ⊥ ⊤ hab
      have hlo := fullRow_singleton g w K hw (fun _ => ⊥) i ⊤
      have hhi := fullRow_singleton g w K hw (fun _ => ⊤) i ⊥
      have el : Function.update (fun _ : ι => (⊥ : α)) i ⊥ = (fun _ => ⊥) := by
        funext j; by_cases hj : j = i <;> simp [hj,Function.update_of_ne]
      have eh : Function.update (fun _ : ι => (⊤ : α)) i ⊤ = (fun _ => ⊤) := by
        funext j; by_cases hj : j = i <;> simp [hj,Function.update_of_ne]
      rw [el,eh] at hs
      rw [abs_sub_comm] at hlo
      have hl := (abs_le.mp hlo).2
      have hh := (abs_le.mp hhi).1
      apply abs_le.mpr
      dsimp [D]
      exact ⟨by linarith only [hs.1,hh,hw.1 (fun _ => ⊥) i],
        by linarith only [hs.2,hl,hw.1 (fun _ => ⊤) i]⟩
  · dsimp [D]
    rw [Finset.sum_add_distrib]
    linarith only [hw.2.1 (fun _ => ⊥),hw.2.1 (fun _ => ⊤)]

/-- Monotone sections: all maximal increments occur at the common lower
corner and are paid by its single row. -/
theorem diminishing_monotone_envelope (g : (ι → α) → ℝ)
    (w : (ι → α) → ι → ℝ) (K : ℝ)
    (hw : FullRows g w K) (hd : DecreasingDifferences g) (hm : Monotone g) :
    ∃ D : ι → ℝ, Envelope g D ∧ ∑ i, D i ≤ K := by
  let D : ι → ℝ := w (fun _ => ⊥)
  refine ⟨D,envelope_ordered_updates g D (hw.1 _) ?_,hw.2.1 _⟩
  intro i x a b hab
  have hx : Function.update x i a ≤ Function.update x i b := by
    intro j
    by_cases hj : j = i
    · subst j; simpa using hab
    · simp [Function.update_of_ne hj]
  rw [abs_of_nonneg (sub_nonneg.mpr (hm hx))]
  have hs := (diminishing_corner_sandwich g hd i x a b hab).2
  have htop : Function.update (fun _ : ι => (⊥ : α)) i b ≤
      Function.update (fun _ : ι => (⊥ : α)) i ⊤ := by
    intro j
    by_cases hj : j = i <;> simp [hj,Function.update_of_ne]
  have hbot : (fun _ : ι => (⊥ : α)) ≤ Function.update (fun _ => ⊥) i a := fun _ => bot_le
  have ht := hm htop
  have hl := hm hbot
  have hr := fullRow_singleton g w K hw (fun _ => ⊥) i ⊤
  have hr' := (abs_le.mp hr).1
  dsimp [D]
  linarith only [hs,ht,hl,hr']

#print axioms Nightfall.CausalObservation.diminishing_chain_envelope
#print axioms Nightfall.CausalObservation.diminishing_binary_envelope
#print axioms Nightfall.CausalObservation.diminishing_monotone_envelope
end Nightfall.CausalObservation
