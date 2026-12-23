import DSStatements

/-! Kernel vectors of positive semidefinite matrices, in the entrywise form used by the
GBC model. -/
namespace Nightfall.DistanceSaturation

open Nightfall.GBC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def form (M : Op ι) (u v : Word ι → ℂ) : ℂ :=
  ∑ x : Word ι, ∑ y : Word ι, star (u x) * M x y * v y

noncomputable def basisVec (z : Word ι) : Word ι → ℂ := fun x => if x = z then 1 else 0

theorem form_add_left (M : Op ι) (u u' v : Word ι → ℂ) :
    form M (u + u') v = form M u v + form M u' v := by
  simp only [form, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem form_add_right (M : Op ι) (u v v' : Word ι → ℂ) :
    form M u (v + v') = form M u v + form M u v' := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem form_smul_left (M : Op ι) (c : ℂ) (u v : Word ι → ℂ) :
    form M (c • u) v = star c * form M u v := by
  simp only [form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

theorem form_smul_right (M : Op ι) (c : ℂ) (u v : Word ι → ℂ) :
    form M u (c • v) = c * form M u v := by
  simp only [form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem form_basis_left (M : Op ι) (z : Word ι) (v : Word ι → ℂ) :
    form M (basisVec z) v = ∑ y : Word ι, M z y * v y := by
  unfold form
  rw [Finset.sum_eq_single z]
  · simp [basisVec]
  · intro x _ hx
    simp [basisVec, hx]
  · simp

theorem sum_mul_basis (M : Op ι) (z x : Word ι) :
    ∑ y : Word ι, M z y * basisVec x y = M z x := by
  rw [Finset.sum_eq_single x]
  · simp [basisVec]
  · intro y _ hy
    simp [basisVec, hy]
  · simp

theorem form_basis_basis (M : Op ι) (x y : Word ι) :
    form M (basisVec x) (basisVec y) = M x y := by
  rw [form_basis_left, sum_mul_basis]

theorem form_star {M : Op ι} (hM : psd M) (u v : Word ι → ℂ) :
    star (form M u v) = form M v u := by
  unfold form
  simp only [star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', star_mul', star_star, ← hM.1 y x]
  ring

/-- A vector on which a positive semidefinite form vanishes is in its kernel. -/
theorem psd_kernel {M : Op ι} (hM : psd M) (v : Word ι → ℂ) (hv : (form M v v).re = 0)
    (z : Word ι) : ∑ y : Word ι, M z y * v y = 0 := by
  by_contra hb
  set b : ℂ := ∑ y : Word ι, M z y * v y with hbdef
  have hbpos : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
  let t : ℝ := ((M z z).re + 1) / (2 * Complex.normSq b)
  let c : ℂ := -((t : ℂ) * star b)
  have h1 : form M (basisVec z) v = b := form_basis_left M z v
  have h2 : form M v (basisVec z) = star b := by rw [← form_star hM, h1]
  have hbb : star b * b = ((Complex.normSq b : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hcc : star c * c = ((Complex.normSq c : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
  have hsc : star c = -((t : ℂ) * b) := by
    show star (-((t : ℂ) * star b)) = _
    rw [star_neg, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
  have hexp : form M (basisVec z + c • v) (basisVec z + c • v) =
      M z z - ((2 * t * Complex.normSq b : ℝ) : ℂ) +
        ((Complex.normSq c : ℝ) : ℂ) * form M v v := by
    rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, form_basis_basis, h1, h2, ← mul_assoc, hcc, hsc]
    push_cast
    rw [← hbb]
    show M z z + -((t : ℂ) * star b) * b + (-((t : ℂ) * b) * star b + _) = _
    ring
  have hpos : 0 ≤ (form M (basisVec z + c • v) (basisVec z + c • v)).re := hM.2 _
  rw [hexp, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, hv,
    mul_zero, add_zero] at hpos
  have ht : 2 * t * Complex.normSq b = (M z z).re + 1 := by
    show 2 * (((M z z).re + 1) / (2 * Complex.normSq b)) * Complex.normSq b = _
    field_simp
  rw [ht] at hpos
  linarith

theorem psd_diag_nonneg {M : Op ι} (hM : psd M) (x : Word ι) : 0 ≤ (M x x).re := by
  have h : 0 ≤ (form M (basisVec x) (basisVec x)).re := hM.2 _
  rwa [form_basis_basis] at h

theorem psd_zero_col {M : Op ι} (hM : psd M) {x : Word ι} (h : (M x x).re = 0)
    (z : Word ι) : M z x = 0 := by
  have h' := psd_kernel hM (basisVec x) (by rw [form_basis_basis]; exact h) z
  rwa [sum_mul_basis] at h'

end Nightfall.DistanceSaturation
