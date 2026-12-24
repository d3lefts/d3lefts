import RCGentleDefs
import Mathlib

/-! # The gentle measurement bound -/

open Matrix ComplexOrder

set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

variable {n : Type} [Fintype n] [DecidableEq n]

theorem exists_eig {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

theorem trace_mul_conj (E U : Matrix n n ℂ) (d : n → ℂ) :
    (E * (U * diagonal d * Uᴴ)).trace = ∑ i, (Uᴴ * E * U) i i * d i := by
  have h1 : E * (U * diagonal d * Uᴴ) = E * U * diagonal d * Uᴴ := by
    simp only [Matrix.mul_assoc]
  have h2 : Uᴴ * (E * U * diagonal d) = Uᴴ * E * U * diagonal d := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]

theorem trace_mul_eig {A : Matrix n n ℂ} (hA : A.IsHermitian) {U : Matrix n n ℂ}
    (hU : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ) (E : Matrix n n ℂ) :
    (E * A).trace.re = ∑ i, ((Uᴴ * E * U) i i).re * hA.eigenvalues i := by
  have h := (congrArg (fun M => (E * M).trace) hU).trans (trace_mul_conj E U _)
  rw [h, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.re_mul_ofReal _ _

theorem sum_eigenvalues_eq_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) (h0 : A.trace = 0) :
    ∑ i, hA.eigenvalues i = 0 := by
  have h := hA.trace_eq_sum_eigenvalues
  rw [h0] at h
  refine Complex.ofReal_eq_zero.mp ?_
  rw [Complex.ofReal_sum]
  exact h.symm

/-- Every effect separates two states by at most the trace distance. -/
theorem trace_effect_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (h0 : A.trace = 0)
    {E : Matrix n n ℂ} (hE : E.PosSemidef) (hE' : (1 - E).PosSemidef) :
    (E * A).trace.re ≤ (∑ i, |hA.eigenvalues i|) / 2 := by
  obtain ⟨U, hU1, _, hU⟩ := exists_eig hA
  rw [trace_mul_eig hA hU E]
  have hs := sum_eigenvalues_eq_zero hA h0
  have hsum : (∑ i, |hA.eigenvalues i|) / 2 =
      ∑ i, (|hA.eigenvalues i| + hA.eigenvalues i) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hs, add_zero]
  rw [hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp : 0 ≤ ((Uᴴ * E * U) i i).re :=
    (Complex.nonneg_iff.mp ((hE.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
  have hq : ((Uᴴ * E * U) i i).re ≤ 1 := by
    have h1 := (Complex.nonneg_iff.mp
      ((hE'.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1, Matrix.sub_apply, Matrix.one_apply_eq,
      Complex.sub_re, Complex.one_re] at h1
    linarith
  rcases le_total 0 (hA.eigenvalues i) with h | h
  · rw [abs_of_nonneg h]
    nlinarith
  · rw [abs_of_nonpos h]
    nlinarith

/-- The trace distance is attained by a projector. -/
theorem exists_projector {A : Matrix n n ℂ} (hA : A.IsHermitian) (h0 : A.trace = 0) :
    ∃ E : Matrix n n ℂ, Eᴴ = E ∧ E * E = E ∧
      (E * A).trace.re = (∑ i, |hA.eigenvalues i|) / 2 := by
  obtain ⟨U, hU1, _, hU⟩ := exists_eig hA
  let p : n → ℂ := fun i => if 0 < hA.eigenvalues i then 1 else 0
  have hpp : diagonal p * diagonal p = diagonal p := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    show (if 0 < hA.eigenvalues i then (1 : ℂ) else 0) * (if 0 < hA.eigenvalues i then 1 else 0) =
      if 0 < hA.eigenvalues i then 1 else 0
    split_ifs <;> simp
  have hps : (diagonal p)ᴴ = diagonal p := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    show star (if 0 < hA.eigenvalues i then (1 : ℂ) else 0) =
      if 0 < hA.eigenvalues i then 1 else 0
    split_ifs <;> simp
  refine ⟨U * diagonal p * Uᴴ, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hps, Matrix.mul_assoc]
  · calc U * diagonal p * Uᴴ * (U * diagonal p * Uᴴ)
        = U * diagonal p * (Uᴴ * U) * diagonal p * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal p * diagonal p) * Uᴴ := by
        rw [hU1, Matrix.mul_one, Matrix.mul_assoc U]
      _ = U * diagonal p * Uᴴ := by rw [hpp]
  · have hd : Uᴴ * (U * diagonal p * Uᴴ) * U = diagonal p := by
      calc Uᴴ * (U * diagonal p * Uᴴ) * U = (Uᴴ * U) * diagonal p * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal p := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    rw [trace_mul_eig hA hU, hd]
    have hs := sum_eigenvalues_eq_zero hA h0
    have hsum : (∑ i, |hA.eigenvalues i|) / 2 =
        ∑ i, (|hA.eigenvalues i| + hA.eigenvalues i) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hs, add_zero]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diagonal_apply_eq]
    show (if 0 < hA.eigenvalues i then (1 : ℂ) else 0).re * _ = _
    split_ifs with h
    · rw [abs_of_pos h, Complex.one_re]
      ring
    · rw [abs_of_nonpos (not_lt.mp h), Complex.zero_re]
      ring

theorem exists_gram {A : Matrix n n ℂ} (hA : A.PosSemidef) : ∃ B : Matrix n n ℂ, A = Bᴴ * B := by
  obtain ⟨U, _, _, hU⟩ := exists_eig hA.isHermitian
  let q : n → ℂ := fun i => ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ)
  have hq : (diagonal q)ᴴ = diagonal q := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hqq : diagonal q * diagonal q =
      diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    show ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ) * ((√(hA.isHermitian.eigenvalues i) : ℝ) : ℂ)
      = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  refine ⟨diagonal q * Uᴴ, hU.trans ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hq, ← hqq]
  simp only [Matrix.mul_assoc]

theorem projector_psd {E : Matrix n n ℂ} (h1 : Eᴴ = E) (h2 : E * E = E) : E.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self E
  rwa [h1, h2] at h

theorem projector_compl {E : Matrix n n ℂ} (h1 : Eᴴ = E) (h2 : E * E = E) :
    (1 - E)ᴴ = 1 - E ∧ (1 - E) * (1 - E) = 1 - E := by
  refine ⟨by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1], ?_⟩
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h2]
  simp

theorem trace_gram_re (M : Matrix n n ℂ) :
    (Mᴴ * M).trace.re = ∑ p : n × n, ‖M p.2 p.1‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- Cauchy–Schwarz for the trace inner product. -/
theorem trace_cauchy (M N : Matrix n n ℂ) :
    (Mᴴ * N).trace.re ≤ √(Mᴴ * M).trace.re * √(Nᴴ * N).trace.re := by
  rw [trace_gram_re, trace_gram_re]
  have h1 : (Mᴴ * N).trace.re ≤ ∑ p : n × n, ‖M p.2 p.1‖ * ‖N p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_star]
  exact h1.trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

theorem gentle_scalar {a c t : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 ≤ c) (hct : c ≤ t)
    (ht : 0 < t) (h : t ≤ √a * √c + √(1 - a) * √(t - c)) : a - c / t ≤ √(1 - t) := by
  have hz : 0 ≤ c / t := div_nonneg hc ht.le
  have hw : 0 ≤ 1 - c / t := by
    rw [sub_nonneg, div_le_one ht]
    exact hct
  have e1 : √c = √t * √(c / t) := by
    rw [← Real.sqrt_mul ht.le]
    congr 1
    field_simp
  have e2 : √(t - c) = √t * √(1 - c / t) := by
    rw [← Real.sqrt_mul ht.le]
    congr 1
    field_simp
  rw [e1, e2] at h
  have hx2 := Real.sq_sqrt ha
  have hy2 := Real.sq_sqrt (sub_nonneg.mpr ha1)
  have hz2 := Real.sq_sqrt hz
  have hw2 := Real.sq_sqrt hw
  have ht2 := Real.sq_sqrt ht.le
  have hs := Real.sqrt_pos.mpr ht
  set x := √a
  set y := √(1 - a)
  set z := √(c / t)
  set w := √(1 - c / t)
  set s := √t
  have h1 : s ≤ x * z + y * w := by
    have : s * s ≤ s * (x * z + y * w) := by nlinarith
    exact le_of_mul_le_mul_left this hs
  have h2 : t ≤ (x * z + y * w) ^ 2 := by
    rw [← ht2]
    exact pow_le_pow_left₀ hs.le h1 2
  have hxy : x ^ 2 + y ^ 2 = 1 := by linarith
  have hzw : z ^ 2 + w ^ 2 = 1 := by linarith
  have h3 : (x * w - y * z) ^ 2 + (x * z + y * w) ^ 2 = 1 := by
    linear_combination (z ^ 2 + w ^ 2) * hxy + hzw
  have h4 : (x * w + y * z) ^ 2 + (x * z - y * w) ^ 2 = 1 := by
    linear_combination (z ^ 2 + w ^ 2) * hxy + hzw
  have h5 : a - c / t = (x * w - y * z) * (x * w + y * z) := by
    linear_combination (-1 : ℝ) * hx2 + hz2 - x ^ 2 * hzw + z ^ 2 * hxy
  refine Real.le_sqrt_of_sq_le ?_
  rw [h5, mul_pow]
  have h6 : (x * w + y * z) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x * z - y * w)]
  nlinarith [sq_nonneg (x * w - y * z), mul_le_mul_of_nonneg_left h6 (sq_nonneg (x * w - y * z))]

theorem traceDist_eq {A B : Matrix n n ℂ} (h : (A - B).IsHermitian) :
    traceDist A B = (∑ i, |h.eigenvalues i|) / 2 := by
  unfold traceDist
  rw [dite_eq_left h]

section Main

variable {P S : Matrix n n ℂ}

theorem trace_compress (hP : P * P = P) : (P * S * P).trace = (P * S).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP]

theorem compress_psd (hPh : Pᴴ = P) (hS : S.PosSemidef) : (P * S * P).PosSemidef := by
  have h := hS.conjTranspose_mul_mul_same P
  rwa [hPh] at h

/-- `Tr(Pσ)` is a nonnegative real. -/
theorem trace_eq_ofReal (hPh : Pᴴ = P) (hP : P * P = P) (hS : S.PosSemidef) :
    0 ≤ (P * S).trace.re ∧ (P * S).trace = ((P * S).trace.re : ℂ) := by
  have h := Complex.nonneg_iff.mp (compress_psd hPh hS).trace_nonneg
  rw [trace_compress hP] at h
  exact ⟨h.1, Complex.ext rfl (by rw [Complex.ofReal_im]; exact h.2.symm)⟩

/-- **Gentle measurement.** -/
theorem gentle (hPh : Pᴴ = P) (hP : P * P = P) (hS : IsDensity S) (ht : 0 < (P * S).trace.re) :
    traceDist S (conditioned P S) ≤ √(1 - (P * S).trace.re) := by
  obtain ⟨hpsd, htr⟩ := hS
  obtain ⟨_, htC⟩ := trace_eq_ofReal hPh hP hpsd
  set t := (P * S).trace.re with htdef
  have hcond : conditioned P S = ((t⁻¹ : ℝ) : ℂ) • (P * S * P) := by
    unfold conditioned
    rw [htC, Complex.ofReal_inv]
  have hherm : (S - conditioned P S).IsHermitian := by
    rw [hcond]
    refine hpsd.isHermitian.sub ?_
    show (((t⁻¹ : ℝ) : ℂ) • (P * S * P))ᴴ = _
    rw [Matrix.conjTranspose_smul, (compress_psd hPh hpsd).isHermitian.eq]
    simp
  have h0 : (S - conditioned P S).trace = 0 := by
    rw [hcond, Matrix.trace_sub, Matrix.trace_smul, trace_compress hP, htr, htC, smul_eq_mul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one, sub_self]
  rw [traceDist_eq hherm]
  obtain ⟨E, hEh, hEE, hE⟩ := exists_projector hherm h0
  rw [← hE]
  obtain ⟨hFh, hFF⟩ := projector_compl hEh hEE
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℂ, S = Bᴴ * B :=
    exists_gram hpsd
  -- the vectors `G Bᴴ` and `G P Bᴴ` for a projector `G`
  have g1 : ∀ G : Matrix n n ℂ, Gᴴ = G → G * G = G →
      ((G * Bᴴ)ᴴ * (G * Bᴴ)).trace = (G * S).trace := by
    intro G h1 h2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1]
    calc (B * G * (G * Bᴴ)).trace = (B * ((G * G) * Bᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (G * Bᴴ * B).trace := by rw [h2, Matrix.trace_mul_comm]
      _ = (G * S).trace := by rw [hB, Matrix.mul_assoc]
  have g2 : ∀ G : Matrix n n ℂ, Gᴴ = G → G * G = G →
      ((G * P * Bᴴ)ᴴ * (G * P * Bᴴ)).trace = (G * (P * S * P)).trace := by
    intro G h1 h2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      h1, hPh]
    calc (B * (P * G) * (G * P * Bᴴ)).trace = (B * (P * (G * G) * P * Bᴴ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (P * G * P * Bᴴ * B).trace := by rw [h2, Matrix.trace_mul_comm]
      _ = (P * (G * P * S)).trace := by rw [hB]; simp only [Matrix.mul_assoc]
      _ = (G * (P * S * P)).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have g3 : ∀ G : Matrix n n ℂ, Gᴴ = G → G * G = G →
      ((G * Bᴴ)ᴴ * (G * P * Bᴴ)).trace = (B * G * P * Bᴴ).trace := by
    intro G h1 h2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1]
    calc (B * G * (G * P * Bᴴ)).trace = (B * (G * G) * P * Bᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]
  have nn : ∀ M : Matrix n n ℂ, 0 ≤ (Mᴴ * M).trace.re := fun M => by
    rw [trace_gram_re]
    positivity
  set a := (E * S).trace.re with hadef
  set c := (E * (P * S * P)).trace.re with hcdef
  have ha' : ((1 - E) * S).trace.re = 1 - a := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr, Complex.sub_re, Complex.one_re]
  have hc' : ((1 - E) * (P * S * P)).trace.re = t - c := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_compress hP, Complex.sub_re]
  have k1 := trace_cauchy (E * Bᴴ) (E * P * Bᴴ)
  have k2 := trace_cauchy ((1 - E) * Bᴴ) ((1 - E) * P * Bᴴ)
  have p1 := nn (E * Bᴴ)
  have p2 := nn (E * P * Bᴴ)
  have p3 := nn ((1 - E) * Bᴴ)
  have p4 := nn ((1 - E) * P * Bᴴ)
  rw [g1 E hEh hEE] at k1 p1
  rw [g2 E hEh hEE] at k1 p2
  rw [g3 E hEh hEE] at k1
  rw [g1 _ hFh hFF, ha'] at k2 p3
  rw [g2 _ hFh hFF, hc'] at k2 p4
  rw [g3 _ hFh hFF] at k2
  have hsum : (B * E * P * Bᴴ).trace.re + (B * (1 - E) * P * Bᴴ).trace.re = t := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add,
      add_sub_cancel, Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      ← hB]
  have hfin : (E * (S - conditioned P S)).trace.re = a - c / t := by
    rw [hcond, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    ring
  rw [hfin]
  exact gentle_scalar p1 (by linarith) p2 (by linarith) ht (by linarith)

/-- **6.4, robust form.** -/
theorem gentle_separation {R : Matrix n n ℂ} (hPh : Pᴴ = P) (hP : P * P = P) (hR : IsDensity R)
    (hS : IsDensity S) (hRP : R = P * R * P) {ε : ℝ} (hd : traceDist R S ≤ ε) (hε : ε < 1) :
    ((1 - P) * S).trace.re ≤ ε ∧ 0 < (P * S).trace.re ∧
      traceDist S (conditioned P S) ≤ √ε := by
  have hherm : (R - S).IsHermitian := hR.1.isHermitian.sub hS.1.isHermitian
  have h0 : (R - S).trace = 0 := by rw [Matrix.trace_sub, hR.2, hS.2, sub_self]
  obtain ⟨hQh, hQQ⟩ := projector_compl hPh hP
  have h1 := trace_effect_le hherm h0 (projector_psd hPh hP) (projector_psd hQh hQQ)
  rw [← traceDist_eq hherm] at h1
  have hPR : P * R = R := by
    rw [hRP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
  rw [Matrix.mul_sub, hPR, Matrix.trace_sub, hR.2, Complex.sub_re, Complex.one_re] at h1
  have h2 : ((1 - P) * S).trace.re = 1 - (P * S).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hS.2, Complex.sub_re, Complex.one_re]
  have h3 : 0 < (P * S).trace.re := by linarith
  exact ⟨by linarith, h3, (gentle hPh hP hS h3).trans (Real.sqrt_le_sqrt (by linarith))⟩

end Main

end Nightfall.RealCond
