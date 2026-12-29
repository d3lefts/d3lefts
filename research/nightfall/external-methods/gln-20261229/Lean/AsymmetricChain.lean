import AsymmetricContraction
import Mathlib.Algebra.Order.Round

open scoped BigOperators
namespace Nightfall.GLN
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {K : Type*} [Field K] [CharZero K]

/-- Tensor pairing is linear in its second argument. -/
theorem tensorPair_add (L : ι → κ → ℤ) (T : ι → K) (u v : κ → K) :
    tensorPair L T (u+v) = tensorPair L T u + tensorPair L T v := by
  classical
  simp only [tensorPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem tensorPair_sub (L : ι → κ → ℤ) (T : ι → K) (u v : κ → K) :
    tensorPair L T (u-v) = tensorPair L T u - tensorPair L T v := by
  classical
  simp only [tensorPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem tensorPair_smul (L : ι → κ → ℤ) (T : ι → K) (c : K) (u : κ → K) :
    tensorPair L T (fun j => c*u j) = c * tensorPair L T u := by
  classical
  unfold tensorPair
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem tensorPair_lincomb (L : ι → κ → ℤ) (T : ι → K) (G : Finset (κ → ℤ))
    (c : (κ → ℤ) → K) :
    tensorPair L T (fun j => ∑ g ∈ G, c g * (g j : K)) =
      ∑ g ∈ G, c g * tensorPair L T (fun j => (g j : K)) := by
  classical
  induction G using Finset.cons_induction with
  | empty => simp [tensorPair]
  | cons g G hg ih =>
    rw [Finset.sum_cons]
    simp_rw [Finset.sum_cons]
    change tensorPair L T ((fun j => c g * (g j : K)) +
      (fun j => ∑ g ∈ G, c g * (g j : K))) = _
    rw [tensorPair_add, tensorPair_smul, ih]

theorem realPair_lincomb (L : ι → κ → ℤ) (f : ι → ℤ) (G : Finset (κ → ℤ))
    (c : (κ → ℤ) → ℝ) :
    realPair L f (fun j => ∑ g ∈ G, c g * (g j : ℝ)) =
    ∑ g ∈ G, c g * realPair L f (fun j => (g j : ℝ)) := by
  change tensorPair L (fun i => (f i : ℝ)) _ = _
  exact tensorPair_lincomb _ _ _ _

/-- Center a general near generator by subtracting rounded integer dictionary
coefficients. Then the kernel-checked contraction theorem applies. -/
theorem centered_generator_annihilated
    (L : ι → κ → ℤ) (F : Set (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (m ε : ℝ)
    (hm : 2 ≤ m) (he : 0 ≤ ε)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hGcard : (G.card : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : near (m^4) F T)
    (hsmall : m^4*ε < 1) (hheight : m^2*(m^2/2+ε) ≤ m^4)
    (z : κ → ℤ) (c : (κ → ℤ) → ℝ)
    (hclose : ∀ j, |(z j : ℝ)-∑ g ∈ G, c g*(g j : ℝ)| ≤ ε) :
    tensorPair L T (fun j => (z j : K)) = 0 := by
  classical
  let z₀ : κ → ℤ := fun j => z j - ∑ g ∈ G, round (c g) * g j
  let v₀ : κ → ℝ := fun j => ∑ g ∈ G, (c g - (round (c g) : ℝ))*(g j : ℝ)
  have hv : ∀ j, |v₀ j| ≤ m^2/2 := by
    intro j
    unfold v₀
    calc
      |∑ g ∈ G, (c g - (round (c g) : ℝ)) * (g j : ℝ)| ≤
          ∑ g ∈ G, |(c g - (round (c g) : ℝ)) * (g j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ G, (1/2 : ℝ)*m := by
        apply Finset.sum_le_sum
        intro g hg
        rw [abs_mul]
        exact mul_le_mul (abs_sub_round (c g)) (hG g hg j) (abs_nonneg _) (by norm_num)
      _ = (G.card : ℝ) * ((1/2)*m) := by simp
      _ ≤ m*(1/2*m) := by gcongr
      _ = m^2/2 := by ring
  have hc : ∀ j, |(z₀ j : ℝ)-v₀ j| ≤ ε := by
    intro j
    have hEq : (z₀ j : ℝ)-v₀ j = (z j : ℝ)-∑ g ∈ G, c g*(g j : ℝ) := by
      dsimp [z₀, v₀]
      push_cast
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hEq]
    exact hclose j
  have ha : ∀ f ∈ F, realPair L f v₀ = 0 := by
    intro f hf
    rw [show v₀ = (fun j => ∑ g ∈ G, (c g-(round (c g) : ℝ))*(g j : ℝ)) by rfl,
      realPair_lincomb]
    exact Finset.sum_eq_zero fun g hg => by rw [hzero f hf g hg, mul_zero]
  obtain ⟨hb, ha'⟩ := contraction_bound (K := K) L z₀ F m ε hm he hI hJ hL hF v₀ hv hc ha hsmall hheight
  have hz₀ : tensorPair L T (fun j => (z₀ j : K)) = 0 := by
    rw [← pair_contract_eq_tensorPair]
    exact hT _ hb ha'
  have hg₀ : ∀ g ∈ G, tensorPair L T (fun j => (g j : K)) = 0 := by
    intro g hg
    have hvg : ∀ j, |(g j : ℝ)| ≤ m^2/2 := fun j => (hG g hg j).trans (by nlinarith)
    obtain ⟨hb, ha⟩ := contraction_bound (K := K) L g F m ε hm he hI hJ hL hF
      (fun j => (g j : ℝ)) hvg (fun j => by simpa using he)
      (fun f hf => hzero f hf g hg) hsmall hheight
    rw [← pair_contract_eq_tensorPair]
    exact hT _ hb ha
  have heq : (fun j => (z j : K)) =
      (fun j => (z₀ j : K)) + (fun j => ∑ g ∈ G, (round (c g) : K) * (g j : K)) := by
    funext j
    simp [z₀]
  rw [heq, tensorPair_add, hz₀, zero_add, tensorPair_lincomb]
  exact Finset.sum_eq_zero fun g hg => by rw [hg₀ g hg, mul_zero]

/-- Discrete factor-two rounding transfer. This replaces connected quotient cover
with an algebraic chain of arbitrarily small steps. -/
theorem asymmetric_reals_from_rounds
    (L : ι → κ → ℤ) (F : Set (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → ℝ) (U : κ → ℝ) (m ε η δ : ℝ)
    (hm : 2 ≤ m) (hη : 0 ≤ η) (hδ : 0 < δ) (hmargin : 2*η < ε)
    (hstep : ∀ j, |δ * U j| ≤ ε - 2*η)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hGcard : (G.card : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : near (m^4) F T)
    (hsmall : m^4*ε < 1) (hheight : m^2 * (m^2/2+ε) ≤ m^4)
    (hrounds : ∀ r : ℝ, ∃ z : κ → ℤ, ∃ c : (κ → ℤ) → ℝ, ∀ j,
      |r*U j - (z j : ℝ) - ∑ g ∈ G, c g * (g j : ℝ)| ≤ η) :
    tensorPair L T U = 0 := by
  classical
  have he : 0 ≤ ε := by linarith
  let good (z : κ → ℤ) := tensorPair L T (fun j => (z j : ℝ)) = 0
  have hgood (z : κ → ℤ) (c : (κ → ℤ) → ℝ)
      (hc : ∀ j, |(z j : ℝ)-∑ g ∈ G, c g*(g j : ℝ)| ≤ ε) : good z :=
    centered_generator_annihilated L F G T m ε hm he hI hJ hGcard hL hF hG hzero hT hsmall hheight z c hc
  have hgoodg : ∀ g ∈ G, good g := by
    intro g hg
    apply hgood g (fun h => if h = g then 1 else 0)
    intro j
    simp [hg, Finset.sum_ite_eq', he]
  have hlin : ∀ c : (κ → ℤ) → ℝ,
      tensorPair L T (fun j => ∑ g ∈ G, c g*(g j : ℝ)) = 0 := by
    intro c
    rw [tensorPair_lincomb]
    exact Finset.sum_eq_zero fun g hg => by rw [hgoodg g hg, mul_zero]
  choose z c hc using fun k : ℕ => hrounds ((k : ℝ)*δ)
  have hz : ∀ k : ℕ, good (z k) := by
    intro k
    induction k with
    | zero =>
      apply hgood (z 0) (fun g => -c 0 g)
      intro j
      have h := hc 0 j
      simp only [Nat.cast_zero, zero_mul, zero_sub] at h
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      have heq : (z 0 j : ℝ) - -(∑ g ∈ G, c 0 g*(g j : ℝ)) =
          - (-(z 0 j : ℝ) - ∑ g ∈ G, c 0 g*(g j : ℝ)) := by ring
      rw [heq, abs_neg]
      exact h.trans (by linarith)
    | succ k ih =>
      have hdiff : good (fun j => z (k+1) j - z k j) := by
        apply hgood _ (fun g => c k g - c (k+1) g)
        intro j
        have e₁ := hc (k+1) j
        have e₀ := hc k j
        have hs := hstep j
        simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
        have heq : (z (k+1) j : ℝ) - (z k j : ℝ) -
          ((∑ g ∈ G, c k g*(g j : ℝ))-(∑ g ∈ G, c (k+1) g*(g j : ℝ))) =
          δ*U j + (((k : ℝ)*δ)*U j - (z k j : ℝ) - ∑ g ∈ G, c k g*(g j : ℝ)) -
          ((((k+1 : ℕ) : ℝ)*δ)*U j - (z (k+1) j : ℝ) - ∑ g ∈ G, c (k+1) g*(g j : ℝ)) := by
            push_cast; ring
        -- The displayed difference is step - error_{k+1} + error_k.
        rw [heq]
        calc
          _ ≤ |δ*U j + (((k : ℝ)*δ)*U j - (z k j : ℝ) - ∑ g ∈ G, c k g*(g j : ℝ))| +
            |((((k+1 : ℕ) : ℝ)*δ)*U j - (z (k+1) j : ℝ) - ∑ g ∈ G, c (k+1) g*(g j : ℝ))| := by
            exact abs_sub _ _
          _ ≤ |δ*U j| + |(((k : ℝ)*δ)*U j - (z k j : ℝ) - ∑ g ∈ G, c k g*(g j : ℝ))| +
            |((((k+1 : ℕ) : ℝ)*δ)*U j - (z (k+1) j : ℝ) - ∑ g ∈ G, c (k+1) g*(g j : ℝ))| := by
            gcongr; exact abs_add_le _ _
          _ ≤ ε := by linarith
      dsimp [good] at hdiff ih ⊢
      simp only [Int.cast_sub] at hdiff
      change tensorPair L T ((fun j => (z (k+1) j : ℝ)) - (fun j => (z k j : ℝ))) = 0 at hdiff
      rw [tensorPair_sub, ih, sub_zero] at hdiff
      exact hdiff
  let B : ℝ := ∑ i, ∑ j, |((L i j : ℝ)*T i)| * η
  have hb (k : ℕ) : |((k : ℝ)*δ)*tensorPair L T U| ≤ B := by
    let E : κ → ℝ := fun j => ((k : ℝ)*δ)*U j - (z k j : ℝ) - ∑ g ∈ G, c k g * (g j : ℝ)
    have hE : ∀ j, |E j| ≤ η := hc k
    have heq : (fun j => ((k : ℝ)*δ)*U j) = (fun j => (z k j : ℝ)) +
        (fun j => ∑ g ∈ G, c k g*(g j : ℝ)) + E := by
      funext j
      simp [E]
    have h0 := hz k
    change tensorPair L T (fun j => (z k j : ℝ)) = 0 at h0
    rw [← tensorPair_smul, heq, tensorPair_add, tensorPair_add, h0, hlin, zero_add, zero_add]
    unfold tensorPair B
    calc
      |∑ i, ∑ j, (L i j : ℝ) * T i * E j| ≤ ∑ i, |∑ j, (L i j : ℝ)*T i*E j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |(L i j : ℝ)*T i*E j| := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |(L i j : ℝ)*T i| * η := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        gcongr; exact hE j
  by_contra hne
  have hpos : 0 < δ*|tensorPair L T U| := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (B/(δ*|tensorPair L T U|))
  have hbad := hb k
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hδ] at hbad
  have hx := (div_lt_iff₀ hpos).mp hk
  nlinarith


/-- Step size exists uniformly on a finite index set. -/
theorem exists_small_step (U : κ → ℝ) (ε η : ℝ) (hm : 2*η < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, |δ*U j| ≤ ε-2*η := by
  classical
  obtain ⟨M', hM'⟩ := Finite.exists_le fun j : κ => |U j|
  let M := max 0 M'
  have hM : 0 ≤ M := le_max_left _ _
  have hbound : ∀ j, |U j| ≤ M := fun j => (hM' j).trans (le_max_right _ _)
  let δ := (ε-2*η)/(M+1)
  have hp : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hp, fun j => ?_⟩
  rw [abs_mul, abs_of_pos hp]
  calc
    δ*|U j| ≤ δ*M := mul_le_mul_of_nonneg_left (hbound j) hp.le
    _ ≤ δ*(M+1) := by gcongr; linarith
    _ = ε-2*η := by dsimp [δ]; field_simp

#print axioms Nightfall.GLN.exists_small_step
#print axioms Nightfall.GLN.centered_generator_annihilated
#print axioms Nightfall.GLN.asymmetric_reals_from_rounds
end Nightfall.GLN
