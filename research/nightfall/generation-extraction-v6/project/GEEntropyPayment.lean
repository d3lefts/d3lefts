import GEComponent
import GEHarmonic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv

/-! Section 4.2: the exact sharp binary entropy charge. The proof uses
the change of sign of the second derivative, so it has no infinite-series
truncation. All logarithms here are natural. -/
namespace Nightfall.GEv6
open Finset Real

/-- h(u) ≥ 4 log(2) u(1-u), with equality at 0, 1/2, 1. -/
theorem binary_entropy_sharp (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4*Real.log 2*x*(1-x) ≤ Real.binEntropy x := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hLhalf : (1/2 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    rw [one_div, Real.log_inv] at h
    dsimp [L]; linarith
  let r := Real.sqrt (1-1/(2*L))
  have hrad : 0 ≤ 1-1/(2*L) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0 < 2*L)).2
    linarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 1-1/(2*L) := Real.sq_sqrt hrad
  have hr1 : r < 1 := by
    have hp : 0 < 1/(2*L) := by positivity
    by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r+1 by linarith)
    nlinarith
  let c := (1-r)/2
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hch : c ≤ 1/2 := by dsimp [c]; linarith
  have hcprod : 8*L*(c*(1-c)) = 1 := by
    calc
      _ = 2*L*(1-r^2) := by dsimp [c]; ring
      _ = _ := by rw [hr2]; field_simp [hL.ne']; ring
  let g : ℝ → ℝ := fun u => Real.binEntropy u - 4*L*u*(1-u)
  let d : ℝ → ℝ := fun u => Real.log (1-u)-Real.log u-4*L*(1-2*u)
  have hgcont : Continuous g := by
    unfold g
    fun_prop
  have hgder (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
      HasDerivAt g (d u) u := by
    have hq : HasDerivAt (fun z : ℝ => 4*L*z*(1-z)) (4*L*(1-2*u)) u := by
      have he := ((hasDerivAt_id u).const_mul (4*L)).mul
        ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u))
      convert he using 1
      · funext z
        simp [Pi.mul_apply,Pi.sub_apply,id] <;> ring
      · simp [Pi.mul_apply,Pi.sub_apply,id] <;> ring
    exact (Real.hasDerivAt_binEntropy hu0.ne' (by linarith)).sub hq
  have hdder (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
      HasDerivAt d (8*L-1/(u*(1-u))) u := by
    have h1 := ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).log
      (show 1-u ≠ 0 by linarith)
    have h2 := (hasDerivAt_id u).log hu0.ne'
    have h3 := ((hasDerivAt_const u (1:ℝ)).sub
      ((hasDerivAt_id u).const_mul (2:ℝ))).const_mul (4*L)
    convert (h1.sub h2).sub h3 using 1
    · rfl
    · simp only [Pi.sub_apply,id_eq]
      field_simp [hu0.ne',show 1-u ≠ 0 by linarith] <;> ring
  have hdc (u : ℝ) (hu0 : 0 < u) (huc : u ≤ c) :
      8*L-1/(u*(1-u)) ≤ 0 := by
    have hu1 : u < 1 := by linarith
    have hp : u*(1-u) ≤ c*(1-c) := by
      have hh := mul_nonneg (sub_nonneg.mpr huc) (show 0 ≤ 1-c-u by linarith)
      nlinarith
    apply sub_nonpos.mpr
    apply (le_div_iff₀ (mul_pos hu0 (by linarith))).2
    exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 8*L)).trans_eq hcprod
  have hdh (u : ℝ) (hcu : c ≤ u) (huh : u ≤ 1/2) :
      0 ≤ 8*L-1/(u*(1-u)) := by
    have hp : c*(1-c) ≤ u*(1-u) := by
      have hh := mul_nonneg (sub_nonneg.mpr hcu) (show 0 ≤ 1-c-u by linarith)
      nlinarith
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (mul_pos (hc0.trans_le hcu) (by linarith))).2
    exact hcprod.symm.trans_le (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 8*L))
  have hg0 : g 0 = 0 := by simp [g]
  have hgh : g (1/2) = 0 := by
    unfold g
    rw [one_div,Real.binEntropy_two_inv]
    dsimp [L]; ring
  have hdhzero : d (1/2) = 0 := by
    unfold d
    norm_num
  have hdmon : MonotoneOn d (Set.Icc c (1/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => 8*L-1/(u*(1-u))) (convex_Icc _ _)
    · intro u hu
      exact (hdder u (hc0.trans_le hu.1) (by linarith [hu.2])).continuousAt.continuousWithinAt
    · intro u hu
      have h' := Set.interior_subset hu
      exact (hdder u (hc0.trans_le h'.1) (by linarith [h'.2])).hasDerivWithinAt
    · intro u hu
      have h' := Set.interior_subset hu
      exact hdh u h'.1 h'.2
  have hganti : AntitoneOn g (Set.Icc c (1/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _) hgcont.continuousOn
    · intro u hu
      have h' := Set.interior_subset hu
      exact (hgder u (hc0.trans_le h'.1) (by linarith [h'.2])).hasDerivWithinAt
    · intro u hu
      have h' := Set.interior_subset hu
      have h := hdmon h' (show (1/2:ℝ) ∈ Set.Icc c (1/2) from ⟨hch,le_rfl⟩) h'.2
      rwa [hdhzero] at h
  have hright (u : ℝ) (hcu : c ≤ u) (huh : u ≤ 1/2) : 0 ≤ g u := by
    have h := hganti ⟨hcu,huh⟩ (show (1/2:ℝ) ∈ Set.Icc c (1/2) from ⟨hch,le_rfl⟩) huh
    rwa [hgh] at h
  have hgconc : ConcaveOn ℝ (Set.Icc 0 c) g := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hgcont.continuousOn
    · intro u hu
      rw [interior_Icc] at hu
      exact (hgder u hu.1 (by linarith [hu.2])).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      have hanti : AntitoneOn d (Set.Ioo 0 c) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => 8*L-1/(u*(1-u))) (convex_Ioo _ _)
        · intro u hu
          exact (hdder u hu.1 (by linarith [hu.2])).continuousAt.continuousWithinAt
        · intro u hu
          have h' := Set.interior_subset hu
          exact (hdder u h'.1 (by linarith [h'.2])).hasDerivWithinAt
        · intro u hu
          have h' := Set.interior_subset hu
          exact hdc u h'.1 h'.2.le
      intro u hu v hv huv
      rw [(hgder u hu.1 (by linarith [hu.2])).deriv,
        (hgder v hv.1 (by linarith [hv.2])).deriv]
      exact hanti hu hv huv
  have hhalf (u : ℝ) (hu0 : 0 ≤ u) (huh : u ≤ 1/2) : 0 ≤ g u := by
    by_cases hc : c ≤ u
    · exact hright u hc huh
    · have ht0 : 0 ≤ u/c := div_nonneg hu0 hc0.le
      have ht1 : u/c ≤ 1 := (div_le_one hc0).mpr (le_of_not_ge hc)
      have h := hgconc.2 (show (0:ℝ) ∈ Set.Icc 0 c from ⟨le_rfl,hc0.le⟩)
        (show c ∈ Set.Icc 0 c from ⟨hc0.le,le_rfl⟩)
        (show 0 ≤ 1-u/c from sub_nonneg.mpr ht1) ht0 (by ring : (1-u/c)+u/c=1)
      simp only [smul_eq_mul, hg0, mul_zero, zero_add] at h
      have he : (u/c)*c = u := by field_simp [hc0.ne']
      rw [he] at h
      exact (mul_nonneg ht0 (hright c le_rfl hch)).trans h
  have hs : 0 ≤ g x := by
    by_cases hx : x ≤ 1/2
    · exact hhalf x hx0 hx
    · have h := hhalf (1-x) (by linarith) (by linarith)
      have he : g (1-x) = g x := by
        unfold g
        rw [Real.binEntropy_one_sub]
        ring
      rwa [he] at h
  exact sub_nonneg.mp hs

/-- The exact entropy payment for merging two masses, valid also at
zero masses. In bits this is 4pq/(p+q), exactly the manuscript charge. -/
theorem pair_entropy_payment (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2*Real.log 2*harmonic p q ≤ negMulLog p + negMulLog q - negMulLog (p+q) := by
  by_cases hz : p+q = 0
  · have hpz : p = 0 := by linarith
    have hqz : q = 0 := by linarith
    simp [hpz,hqz,harmonic]
  · have hs : 0 < p+q := lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hz)
    let u := p/(p+q)
    have hu0 : 0 ≤ u := div_nonneg hp hs.le
    have hu1 : u ≤ 1 := (div_le_one hs).mpr (by linarith)
    have hpu : (p+q)*u = p := by dsimp [u]; field_simp
    have hqu : (p+q)*(1-u) = q := by linarith
    have hE : negMulLog p + negMulLog q - negMulLog (p+q) =
        (p+q)*Real.binEntropy u := by
      have h1 := Real.negMulLog_mul (p+q) u
      have h2 := Real.negMulLog_mul (p+q) (1-u)
      rw [hpu] at h1
      rw [hqu] at h2
      rw [h1,h2,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
    calc
      _ = (p+q)*(4*Real.log 2*u*(1-u)) := by
        unfold harmonic
        dsimp [u]
        field_simp [hz] <;> ring
      _ ≤ (p+q)*Real.binEntropy u :=
        mul_le_mul_of_nonneg_left (binary_entropy_sharp u hu0 hu1) hs.le
      _ = _ := hE.symm

end Nightfall.GEv6
