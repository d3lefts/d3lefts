import GEWyner

/-! Product generators on a support with no Hamming-distance-one pair
are point masses at each positive latent. In the binary case the local
odd-parity event masses alone certify this support condition. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.Route1Polylog
open Nightfall.ProductSpace.Mixture

section Support
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]

def NoSingleFlipSupport (p : (ι → α) → ℝ) : Prop :=
  ∀ x y, 0 < p x → 0 < p y → ∀ i, (∀ j, j ≠ i → x j = y j) → x i = y i

theorem positive_product_latent_support (p : (ι → α) → ℝ)
    (G : Generator ProductAllowed p) (t : Fin G.n) (hw : 0 < G.w t)
    (x : ι → α) (hx : 0 < G.Q t x) : 0 < p x := by
  have hle : G.w t * G.Q t x ≤ ∑ s, G.w s * G.Q s x :=
    Finset.single_le_sum (fun s _ => mul_nonneg (G.w_nonneg s) (G.Q_nonneg s x))
      (mem_univ t)
  have he := congrFun G.output x
  unfold mixture at he
  rw [← he]
  exact (mul_pos hw hx).trans_le hle

theorem product_latent_positive_unique (p : (ι → α) → ℝ)
    (hsep : NoSingleFlipSupport p) (G : Generator ProductAllowed p)
    (t : Fin G.n) (hw : 0 < G.w t) (x y : ι → α)
    (hx : 0 < G.Q t x) (hy : 0 < G.Q t y) : x = y := by
  funext i
  let z := hybrid ({i} : Finset ι) x y
  have hz : 0 < G.Q t z := product_positive_hybrid _ (G.Q_allowed t) _ x y hx hy
  have he := hsep z y (positive_product_latent_support p G t hw z hz)
    (positive_product_latent_support p G t hw y hy) i
    (fun j hj => by simp [z, hybrid, hj])
  simpa [z, hybrid] using he

theorem product_latent_entropy_zero (p : (ι → α) → ℝ)
    (hsep : NoSingleFlipSupport p) (G : Generator ProductAllowed p)
    (t : Fin G.n) (hw : 0 < G.w t) : entropy (G.Q t) = 0 := by
  classical
  have hex : ∃ x, 0 < G.Q t x := by
    by_contra! hn
    have hs : (∑ x, G.Q t x) ≤ 0 := Finset.sum_nonpos (fun x _ => hn x)
    rw [G.Q_total] at hs
    norm_num at hs
  obtain ⟨x, hx⟩ := hex
  have hz (y : ι → α) (hne : y ≠ x) : G.Q t y = 0 := by
    apply le_antisymm _ (G.Q_nonneg t y)
    by_contra! hp
    exact hne (product_latent_positive_unique p hsep G t hw y x hp hx)
  have hone : G.Q t x = 1 := by
    calc
      G.Q t x = ∑ y, G.Q t y := by
        symm
        rw [Finset.sum_eq_single x]
        · intro y _ hne
          exact hz y hne
        · simp
      _ = 1 := G.Q_total t
  unfold entropy
  apply Finset.sum_eq_zero
  intro y _
  by_cases h : y = x
  · subst y
    simp [hone, Real.negMulLog]
  · simp [hz y h, Real.negMulLog]

theorem wyner_eq_entropy_of_no_single_flip (p : (ι → α) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hsep : NoSingleFlipSupport p) : wynerCI p = entropy p := by
  obtain ⟨G, hG⟩ := wyner_generator_exists p hp hp1
  rw [wyner_minimum_cost p G hG]
  unfold Generator.cost generatorInfo
  rw [G.output]
  have hz : (∑ t, G.w t * entropy (G.Q t)) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    by_cases h : G.w t = 0
    · simp [h]
    · rw [product_latent_entropy_zero p hsep G t
        (lt_of_le_of_ne (G.w_nonneg t) (Ne.symm h)), mul_zero]
  rw [hz, sub_zero]

end Support

section Parity
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def oddParityReadoutMass (p : (ι → Bool) → ℝ)
    (i j l : ι) : ℝ :=
  ∑ x, (if ((x i ^^ x j) ^^ x l) = true then p x else 0)

theorem positive_word_even_of_zero_odd_readout (p : (ι → Bool) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (i j l : ι) (h0 : oddParityReadoutMass p i j l = 0)
    (x : ι → Bool) (hx : 0 < p x) :
    ((x i ^^ x j) ^^ x l) = false := by
  cases h : ((x i ^^ x j) ^^ x l)
  · rfl
  · exfalso
    have hle : p x ≤ oddParityReadoutMass p i j l := by
      have hs := Finset.single_le_sum
        (s := (univ : Finset (ι → Bool)))
        (f := fun y => if ((y i ^^ y j) ^^ y l) = true then p y else 0)
        (fun y _ => by split <;> first | exact hp y | exact le_rfl)
        (mem_univ x)
      simpa [h, oddParityReadoutMass] using hs
    rw [h0] at hle
    exact (not_le_of_gt hx) hle

theorem zero_odd_readouts_no_single_flip (p : (ι → Bool) → ℝ)
    (hp : ∀ x, 0 ≤ p x)
    (hchecks : ∀ i, ∃ j l, j ≠ i ∧ l ≠ i ∧ oddParityReadoutMass p i j l = 0) :
    NoSingleFlipSupport p := by
  intro x y hx hy i hagree
  obtain ⟨j, l, hji, hli, h0⟩ := hchecks i
  have x0 := positive_word_even_of_zero_odd_readout p hp i j l h0 x hx
  have y0 := positive_word_even_of_zero_odd_readout p hp i j l h0 y hy
  rw [hagree j hji, hagree l hli] at x0
  have hχ := x0.trans y0.symm
  revert hχ
  cases x i <;> cases y i <;> cases y j <;> cases y l <;> decide

/-- Three-coordinate parity data force the actual finite-latent Wyner
cost to equal the entropy of the candidate output law. -/
theorem wyner_eq_entropy_of_zero_odd_readouts (p : (ι → Bool) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hchecks : ∀ i, ∃ j l, j ≠ i ∧ l ≠ i ∧ oddParityReadoutMass p i j l = 0) :
    wynerCI p = entropy p :=
  wyner_eq_entropy_of_no_single_flip p hp hp1 (zero_odd_readouts_no_single_flip p hp hchecks)

end Parity
end Nightfall.GEv6
