import AsymmetricChain
import AsymmetricParameters
import SharpBohr
import SharpCos
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped BigOperators
open Finset
namespace Nightfall.GLN
open Fourier
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {K : Type*} [Field K] [CharZero K]
noncomputable section

theorem central_binomial_bound (n : ℕ) (hn : 0 < n) :
    (4 : ℝ)^n ≤ (2*Real.sqrt (n : ℝ)) * ((2*n).choose n : ℝ) := by
  have h := central_binomial_square_bound n (by omega)
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have hsq : ((4 : ℝ)^n)^2 ≤ ((2*Real.sqrt (n : ℝ))*((2*n).choose n : ℝ))^2 := by
    calc
      ((4 : ℝ)^n)^2 = (16:ℝ)^n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      _ ≤ 4*(n : ℝ)*(Nat.centralBinom n : ℝ)^2 := h
      _ = _ := by
        rw [mul_pow, mul_pow, hs]
        norm_num [Nat.centralBinom]
  exact le_of_sq_le_sq hsq (by positivity)

/-- The half-radius Bohr estimate supplies rounds for each real multiple.
The original GLN harmonic-averaging construction is used with the improved
central estimate and Gaussian cosine coefficient. -/
theorem rounds_of_hull10 (m : ℝ) (hm : 2 ≤ m)
    (hJ : (Fintype.card κ : ℝ) ≤ m)
    (G : Finset (κ → ℤ)) (U : κ → ℝ)
    (hU : Fourier.Hull (m^10) G U) :
    let η := 1/(2*(m^4+1))
    ∀ r : ℝ, ∃ z : κ → ℤ, ∃ c : (κ → ℤ) → ℝ, ∀ j,
      |r*U j - (z j : ℝ) - ∑ g ∈ G, c g*(g j : ℝ)| ≤ η := by
  dsimp
  intro r
  let n : ℕ := ⌊m^10⌋₊
  let η : ℝ := 1/(2*(m^4+1))
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hNle : (n : ℝ) ≤ m^10 := Nat.floor_le (by positivity)
  have hpi : (312/100 : ℝ)^2 ≤ Real.pi^2 := by
    nlinarith [pi_gt_312, Real.pi_pos]
  obtain ⟨hn, hp⟩ := asymmetric_fourier_parameter_half m (Fintype.card κ : ℝ) (Real.pi^2) hm (by positivity) hJ hpi
  change 0 < n at hn
  change (Fintype.card κ : ℝ) * Real.log (2 * Real.sqrt (n : ℝ)) <
      Real.pi^2 * η^2 * (n : ℝ) at hp
  have hbase : 0 < 2*Real.sqrt (n : ℝ) := by positivity
  have hcut : ((2*Real.sqrt (n : ℝ))^Fintype.card κ) <
      Real.exp (Real.pi^2 * η^2)^n := by
    calc
      _ = Real.exp ((Fintype.card κ : ℝ)*Real.log (2*Real.sqrt (n : ℝ))) := by
        rw [Real.exp_nat_mul, Real.exp_log hbase]
      _ < Real.exp (Real.pi^2*η^2*(n : ℝ)) := Real.exp_lt_exp.mpr hp
      _ = _ := by rw [mul_comm (Real.pi^2*η^2) (n : ℝ), Real.exp_nat_mul]
  have hr : Fourier.Hull (n : ℝ) G (fun j => r*U j) :=
    (hU.comp (AddMonoidHom.mulLeft r)).mono hNle
  obtain ⟨z, hz⟩ := Fourier.Hull.near_sharp hr hη (central_binomial_bound n hn) hcut
  obtain ⟨u, hu, huclose⟩ := hz
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨z, c, fun j => by simpa [η, Fourier.ofInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using huclose j⟩

theorem near_of_hull_reals (m : ℝ) (F : Finset (ι → ℤ)) (T : ι → ℝ)
    (hT : Fourier.Hull m F T) : Nightfall.GLN.near m (F : Set (ι → ℤ)) T := by
  intro L hL hF
  apply hT L hL
  intro f hf
  have h := hF f hf
  simp only [pair] at h
  exact_mod_cast h

theorem tensor_asymmetric_reals
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → ℝ) (U : κ → ℝ) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hGc : (G.card : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^10) G U) :
    tensorPair L T U = 0 := by
  let ε : ℝ := 1/(m^4+1/2)
  let η : ℝ := 1/(2*(m^4+1))
  obtain ⟨hη, hmargin, hsmall, hheight⟩ := margin_epsilon_conditions m hm
  change 0 ≤ η at hη
  change 2*η < ε at hmargin
  obtain ⟨δ, hδ, hstep⟩ := exists_small_step U ε η hmargin
  exact asymmetric_reals_from_rounds L (F : Set (ι → ℤ)) G T U m ε η δ hm hη hδ hmargin hstep
    hI hJ hGc hL hF hG hzero (near_of_hull_reals _ _ _ hT) hsmall hheight
    (rounds_of_hull10 m hm hJ G U hU)

theorem tensorPair_lincomb_right {a : Type*} (L : ι → κ → ℤ) (T : ι → K)
    (S : Finset a) (c : a → K) (U : a → κ → K) :
    tensorPair L T (fun j => ∑ s ∈ S, c s * U s j) =
      ∑ s ∈ S, c s * tensorPair L T (U s) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp [tensorPair]
  | cons g S hg ih =>
    simp_rw [Finset.sum_cons]
    change tensorPair L T ((fun j => c g * U g j) + (fun j => ∑ s ∈ S, c s * U s j)) = _
    rw [tensorPair_add, tensorPair_smul, ih]

theorem tensorPair_swap (L : ι → κ → ℤ) (T : ι → K) (U : κ → K) :
    tensorPair L T U = tensorPair (fun j i => L i j) U T := by
  classical
  unfold tensorPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem tensorPair_lincomb_left {a : Type*} (L : ι → κ → ℤ) (S : Finset a)
    (c : a → K) (T : a → ι → K) (U : κ → K) :
    tensorPair L (fun i => ∑ s ∈ S, c s * T s i) U =
      ∑ s ∈ S, c s * tensorPair L (T s) U := by
  rw [tensorPair_swap, tensorPair_lincomb_right]
  apply Finset.sum_congr rfl
  intro s hs
  rw [tensorPair_swap]

/-- Arbitrary characteristic-zero fields: reduce both vectors coefficientwise
using a rational basis, use the real theorem, and expand the finite supports. -/
theorem tensor_asymmetric_field
    (L : ι → κ → ℤ) (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (hGc : (G.card : ℝ) ≤ m)
    (hL : ∀ i j, |(L i j : ℝ)| ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L f (fun j => (g j : ℝ)) = 0)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^10) G U) :
    tensorPair L T U = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  let ST := univ.biUnion fun i => (b.repr (T i)).support
  let SU := univ.biUnion fun j => (b.repr (U j)).support
  have hcoef (a c : _) : tensorPair L (fun i => (b.repr (T i) a : K))
      (fun j => (b.repr (U j) c : K)) = 0 := by
    have hTa : Fourier.Hull (m^4) F (fun i => (b.repr (T i) a : ℝ)) := by
      exact (hT.comp (b.coord a).toAddMonoidHom).comp (Rat.castHom ℝ).toAddMonoidHom
    have hUc : Fourier.Hull (m^10) G (fun j => (b.repr (U j) c : ℝ)) := by
      exact (hU.comp (b.coord c).toAddMonoidHom).comp (Rat.castHom ℝ).toAddMonoidHom
    have h₀ := tensor_asymmetric_reals L F G _ _ m hm hI hJ hGc hL hF hG hzero hTa hUc
    have hQ : tensorPair L (fun i => b.repr (T i) a) (fun j => b.repr (U j) c) = (0 : ℚ) := by
      have hcast : ((tensorPair L (fun i => b.repr (T i) a) (fun j => b.repr (U j) c) : ℚ) : ℝ) = 0 := by
        simpa only [tensorPair, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using h₀
      exact_mod_cast hcast
    have hK := congrArg (fun q : ℚ => (q : K)) hQ
    simpa only [tensorPair, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] using hK
  have hTexp : T = fun i => ∑ a ∈ ST, b a * (b.repr (T i) a : K) := by
    funext i
    conv_lhs => rw [← b.linearCombination_repr (T i), Finsupp.linearCombination_apply]
    rw [Finsupp.sum]
    symm
    have hs : (b.repr (T i)).support ⊆ ST :=
      subset_biUnion_of_mem (fun i => (b.repr (T i)).support) (mem_univ i)
    rw [Finset.sum_subset hs]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Rat.smul_def, mul_comm]
    · intro a ha hna
      rw [Finsupp.notMem_support_iff.mp hna]
      simp
  have hUexp : U = fun j => ∑ c ∈ SU, b c * (b.repr (U j) c : K) := by
    funext j
    conv_lhs => rw [← b.linearCombination_repr (U j), Finsupp.linearCombination_apply]
    rw [Finsupp.sum]
    symm
    have hs : (b.repr (U j)).support ⊆ SU :=
      subset_biUnion_of_mem (fun j => (b.repr (U j)).support) (mem_univ j)
    rw [Finset.sum_subset hs]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Rat.smul_def, mul_comm]
    · intro a ha hna
      rw [Finsupp.notMem_support_iff.mp hna]
      simp
  conv_lhs => rw [hTexp, hUexp]
  rw [tensorPair_lincomb_left]
  apply Finset.sum_eq_zero
  intro a ha
  rw [tensorPair_lincomb_right]
  have hsum : ∑ c ∈ SU, b c * tensorPair L (fun i => ((b.repr (T i)) a : K))
      (fun j => ((b.repr (U j)) c : K)) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [hcoef a c, mul_zero]
  rw [hsum, mul_zero]

/-- Asymmetric GLN near-Kronecker theorem on flattened finite vector indices.
This has the same hypotheses as source near_kronecker modulo reindexing and
the separately imposed asymmetric heights. -/
theorem hull_tensor_asymmetric
    (F : Finset (ι → ℤ)) (G : Finset (κ → ℤ)) (D : Finset (ι × κ → ℤ))
    (T : ι → K) (U : κ → K) (m : ℝ)
    (hm : 2 ≤ m)
    (hI : (Fintype.card ι : ℝ) ≤ m) (hJ : (Fintype.card κ : ℝ) ≤ m)
    (_hFc : (F.card : ℝ) ≤ m) (hGc : (G.card : ℝ) ≤ m)
    (hF : ∀ f ∈ F, ∀ i, |(f i : ℝ)| ≤ m)
    (hG : ∀ g ∈ G, ∀ j, |(g j : ℝ)| ≤ m)
    (hD : ∀ f ∈ F, ∀ g ∈ G, (fun p : ι × κ => f p.1 * g p.2) ∈ D)
    (hT : Fourier.Hull (m^4) F T) (hU : Fourier.Hull (m^10) G U) :
    Fourier.Hull m D (fun p => T p.1 * U p.2) := by
  classical
  intro L hL hAnn
  let L' : ι → κ → ℤ := fun i j => L (i,j)
  have hzero : ∀ f ∈ F, ∀ g ∈ G, realPair L' f (fun j => (g j : ℝ)) = 0 := by
    intro f hf g hg
    have h₀ := hAnn _ (hD f hf g hg)
    have h₁ : (∑ p : ι × κ, (L p : ℝ) * ((f p.1 : ℝ) * (g p.2 : ℝ))) = 0 := by
      exact_mod_cast h₀
    rw [Fintype.sum_prod_type] at h₁
    unfold realPair L'
    simpa only [mul_assoc] using h₁
  have ht := tensor_asymmetric_field L' F G T U m hm hI hJ hGc (fun i j => hL (i,j))
    hF hG hzero hT hU
  rw [Fintype.sum_prod_type]
  unfold tensorPair L' at ht
  simpa only [mul_assoc] using ht

#print axioms Nightfall.GLN.central_binomial_bound
#print axioms Nightfall.GLN.rounds_of_hull10
#print axioms Nightfall.GLN.tensor_asymmetric_reals
#print axioms Nightfall.GLN.tensor_asymmetric_field
#print axioms Nightfall.GLN.hull_tensor_asymmetric
end
end Nightfall.GLN
