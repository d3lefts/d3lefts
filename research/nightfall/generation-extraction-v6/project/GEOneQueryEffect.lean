import GEOneQueryFourier

/-! Section 4.1–4.2, physical effect bridge. An effect `0 ⪯ K ⪯ I` is a Hermitian matrix
whose quadratic form lies between `0` and `‖z‖²`. We prove the centered row-energy bound
`∑_b |(K - I/2)_{ab}|² ≤ 1/4` and Hermitian entry-norm symmetry used by Lemma 4.1, and that
the compression `M† K M + (I - M† M)/2` of an effect by any contraction `M` is again an
effect, with centered part exactly `M† (K - I/2) M`. -/

namespace Nightfall.GEv6.OneQuery
open Finset

section Effect
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form `⟨z, K z⟩`. -/
noncomputable def qform (K : ι → ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (z i) * K i j * z j

/-- `0 ⪯ K ⪯ I`: Hermitian with quadratic form between `0` and `‖z‖²`. -/
structure IsEffect (K : ι → ι → ℂ) : Prop where
  herm : ∀ i j, K j i = star (K i j)
  nonneg : ∀ z : ι → ℂ, 0 ≤ (qform K z).re
  le_one : ∀ z : ι → ℂ, (qform K z).re ≤ ∑ i, ‖z i‖ ^ 2

/-- The centered effect `K - I/2`. -/
noncomputable def center (K : ι → ι → ℂ) (i j : ι) : ℂ :=
  K i j - if i = j then ((1 / 2 : ℝ) : ℂ) else 0

theorem star_mul_self_re (u : ℂ) : (star u * u).re = ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem qform_sub (K : ι → ι → ℂ) (x y : ι → ℂ) :
    qform K (x - y) = qform K x - (∑ i, ∑ j, star (x i) * K i j * y j)
      - (∑ i, ∑ j, star (y i) * K i j * x j) + qform K y := by
  unfold qform
  simp only [Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- `(K²)_{aa} ≤ K_{aa}` for an effect, i.e. `∑_b |K_{ab}|² ≤ K_{aa}`. -/
theorem effect_row_energy {K : ι → ι → ℂ} (hK : IsEffect K) (a : ι) :
    ∑ j, ‖K a j‖ ^ 2 ≤ (K a a).re := by
  let e : ι → ℂ := fun j => if j = a then 1 else 0
  let k : ι → ℂ := fun j => K j a
  have h1 := hK.nonneg (e - k)
  have h2 := hK.le_one k
  rw [qform_sub] at h1
  have hse : ∀ i, star (e i) = e i := by
    intro i
    by_cases h : i = a <;> simp [e, h]
  have hee : qform K e = K a a := by
    unfold qform
    simp only [hse]
    simp [e]
  have hek : (∑ i, ∑ j, star (e i) * K i j * k j) = ∑ j, K a j * K j a := by
    simp only [hse]
    simp [e, k]
  have hke : (∑ i, ∑ j, star (k i) * K i j * e j) = ∑ i, star (K i a) * K i a := by
    simp [e, k]
  have r1 : (∑ j, K a j * K j a).re = ∑ j, ‖K a j‖ ^ 2 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hK.herm a j, mul_comm, star_mul_self_re]
  have r2 : (∑ i, star (K i a) * K i a).re = ∑ i, ‖K i a‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => star_mul_self_re _)
  rw [hee, hek, hke] at h1
  simp only [Complex.add_re, Complex.sub_re] at h1
  rw [r1, r2] at h1
  have hk : ∑ i, ‖k i‖ ^ 2 = ∑ i, ‖K i a‖ ^ 2 := rfl
  rw [hk] at h2
  linarith

theorem effect_diag_im {K : ι → ι → ℂ} (hK : IsEffect K) (a : ι) : (K a a).im = 0 := by
  have h := congrArg Complex.im (hK.herm a a)
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

/-- **Centered row energy.** For an effect, `∑_b |(K - I/2)_{ab}|² ≤ 1/4`. -/
theorem center_row_energy {K : ι → ι → ℂ} (hK : IsEffect K) (a : ι) :
    ∑ j, ‖center K a j‖ ^ 2 ≤ 1 / 4 := by
  have hreal := effect_diag_im hK a
  have hdiag : ‖center K a a‖ ^ 2 = ((K a a).re - 1 / 2) ^ 2 := by
    simp only [center, eq_self_iff_true, if_true]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hreal]
    ring
  have hKaa : ‖K a a‖ ^ 2 = (K a a).re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hreal]
    ring
  have hoff : ∀ j ∈ Finset.univ.erase a, ‖center K a j‖ ^ 2 = ‖K a j‖ ^ 2 := by
    intro j hj
    have hja : a ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
    simp [center, hja]
  have e1 : ‖center K a a‖ ^ 2 + ∑ j ∈ Finset.univ.erase a, ‖center K a j‖ ^ 2 =
      ∑ j, ‖center K a j‖ ^ 2 := Finset.add_sum_erase _ _ (Finset.mem_univ a)
  have e2 : ‖K a a‖ ^ 2 + ∑ j ∈ Finset.univ.erase a, ‖K a j‖ ^ 2 =
      ∑ j, ‖K a j‖ ^ 2 := Finset.add_sum_erase _ _ (Finset.mem_univ a)
  rw [Finset.sum_congr rfl hoff] at e1
  have hrow := effect_row_energy hK a
  have hsq : ((K a a).re - 1 / 2) ^ 2 = (K a a).re ^ 2 - (K a a).re + 1 / 4 := by ring
  linarith

/-- Hermitian entry-norm symmetry of the centered effect. -/
theorem center_norm_symm {K : ι → ι → ℂ} (hK : IsEffect K) (a b : ι) :
    ‖center K a b‖ = ‖center K b a‖ := by
  by_cases h : a = b
  · rw [h]
  · have hba : b ≠ a := Ne.symm h
    simp only [center, if_neg h, if_neg hba, sub_zero]
    rw [hK.herm a b, norm_star]

end Effect

section Compression
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- `M x`. -/
noncomputable def mapVec (M : ι → κ → ℂ) (x : κ → ℂ) : ι → ℂ :=
  fun i => ∑ c, M i c * x c

/-- `M† K M + (I - M† M)/2`, the compression of `K` by `M` padded to an effect. -/
noncomputable def compress (M : ι → κ → ℂ) (K : ι → ι → ℂ) (c d : κ) : ℂ :=
  (∑ i, ∑ j, star (M i c) * K i j * M j d) +
    ((1 / 2 : ℝ) : ℂ) * ((if c = d then 1 else 0) - ∑ i, star (M i c) * M i d)

theorem sum4_swap {β : Type*} [AddCommMonoid β] (F : ι → ι → κ → κ → β) :
    (∑ i, ∑ j, ∑ c, ∑ d, F i j c d) = ∑ c, ∑ d, ∑ i, ∑ j, F i j c d := by
  calc (∑ i, ∑ j, ∑ c, ∑ d, F i j c d) = ∑ i, ∑ c, ∑ j, ∑ d, F i j c d :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ c, ∑ d, ∑ j, F i j c d :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ i, ∑ d, ∑ j, F i j c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ i, ∑ j, F i j c d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

theorem qform_conj (M : ι → κ → ℂ) (K : ι → ι → ℂ) (x : κ → ℂ) :
    (∑ c, ∑ d, star (x c) * (∑ i, ∑ j, star (M i c) * K i j * M j d) * x d) =
      qform K (mapVec M x) := by
  have hl : (∑ c, ∑ d, star (x c) * (∑ i, ∑ j, star (M i c) * K i j * M j d) * x d) =
      ∑ c, ∑ d, ∑ i, ∑ j, star (x c) * star (M i c) * K i j * M j d * x d := by
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    ring
  have hr : (∑ i, ∑ j, star (∑ c, M i c * x c) * K i j * ∑ d, M j d * x d) =
      ∑ i, ∑ j, ∑ c, ∑ d, star (x c) * star (M i c) * K i j * M j d * x d := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [star_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [star_mul']
    ring
  rw [hl]
  simp only [qform, mapVec]
  rw [hr]
  exact (sum4_swap (fun i j c d => star (x c) * star (M i c) * K i j * M j d * x d)).symm

theorem qform_gram (M : ι → κ → ℂ) (x : κ → ℂ) :
    (∑ c, ∑ d, star (x c) * (∑ i, star (M i c) * M i d) * x d) =
      ∑ i, star (mapVec M x i) * mapVec M x i := by
  have h := qform_conj M (fun i j => if i = j then 1 else 0) x
  have hl : ∀ c d, (∑ i, ∑ j, star (M i c) * (if i = j then (1 : ℂ) else 0) * M j d) =
      ∑ i, star (M i c) * M i d := by
    intro c d
    apply Finset.sum_congr rfl; intro i _
    simp
  simp only [hl] at h
  rw [h]
  simp only [qform]
  apply Finset.sum_congr rfl; intro i _
  simp

theorem qform_delta (x : κ → ℂ) :
    (∑ c, ∑ d, star (x c) * (if c = d then (1 : ℂ) else 0) * x d) =
      ∑ c, star (x c) * x c := by
  apply Finset.sum_congr rfl; intro c _
  simp

/-- The quadratic form of the padded compression. -/
theorem qform_compress (M : ι → κ → ℂ) (K : ι → ι → ℂ) (x : κ → ℂ) :
    (qform (compress M K) x).re = (qform K (mapVec M x)).re +
      (1 / 2) * ((∑ c, ‖x c‖ ^ 2) - ∑ i, ‖mapVec M x i‖ ^ 2) := by
  have ht : ∀ c d, star (x c) * ((∑ i, ∑ j, star (M i c) * K i j * M j d) +
      ((1 / 2 : ℝ) : ℂ) * ((if c = d then (1 : ℂ) else 0) - ∑ i, star (M i c) * M i d)) * x d =
      star (x c) * (∑ i, ∑ j, star (M i c) * K i j * M j d) * x d +
        ((1 / 2 : ℝ) : ℂ) * (star (x c) * (if c = d then (1 : ℂ) else 0) * x d -
          star (x c) * (∑ i, star (M i c) * M i d) * x d) := by
    intro c d
    ring
  have hsplit : qform (compress M K) x =
      (∑ c, ∑ d, star (x c) * (∑ i, ∑ j, star (M i c) * K i j * M j d) * x d) +
        ((1 / 2 : ℝ) : ℂ) * ((∑ c, ∑ d, star (x c) * (if c = d then (1 : ℂ) else 0) * x d) -
          ∑ c, ∑ d, star (x c) * (∑ i, star (M i c) * M i d) * x d) := by
    simp only [qform, compress, ht, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  rw [hsplit, qform_conj, qform_delta, qform_gram]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum, zero_mul, sub_zero]
  simp only [star_mul_self_re]

/-- **Compression by a contraction preserves effects.** -/
theorem compress_isEffect {M : ι → κ → ℂ} {K : ι → ι → ℂ} (hK : IsEffect K)
    (hM : ∀ x : κ → ℂ, ∑ i, ‖mapVec M x i‖ ^ 2 ≤ ∑ c, ‖x c‖ ^ 2) :
    IsEffect (compress M K) where
  herm := by
    intro c d
    have hh : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    have hδ : star (if c = d then (1 : ℂ) else 0) = if d = c then 1 else 0 := by
      by_cases h : c = d
      · simp [h]
      · simp [h, Ne.symm h]
    unfold compress
    simp only [star_add, star_mul', star_sub, star_sum, star_star, hh, hδ]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hK.herm i j]
      ring
    · congr 2
      apply Finset.sum_congr rfl; intro i _
      ring
  nonneg := by
    intro x
    rw [qform_compress]
    have h1 := hK.nonneg (mapVec M x)
    have h2 := hM x
    linarith
  le_one := by
    intro x
    rw [qform_compress]
    have h1 := hK.le_one (mapVec M x)
    have h2 := hM x
    linarith

/-- The centered part of the padded compression is `M† (K - I/2) M`. -/
theorem center_compress (M : ι → κ → ℂ) (K : ι → ι → ℂ) (c d : κ) :
    center (compress M K) c d = ∑ i, ∑ j, star (M i c) * center K i j * M j d := by
  have hd : ∀ i, (∑ j, star (M i c) * (if i = j then ((1 / 2 : ℝ) : ℂ) else 0) * M j d) =
      ((1 / 2 : ℝ) : ℂ) * (star (M i c) * M i d) := by
    intro i
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    ring
  have h : (∑ i, ∑ j, star (M i c) * center K i j * M j d) =
      (∑ i, ∑ j, star (M i c) * K i j * M j d) -
        ((1 / 2 : ℝ) : ℂ) * ∑ i, star (M i c) * M i d := by
    simp only [center, mul_sub, sub_mul, Finset.sum_sub_distrib, hd, Finset.mul_sum]
  rw [h]
  unfold center compress
  split_ifs <;> ring

end Compression
end Nightfall.GEv6.OneQuery
