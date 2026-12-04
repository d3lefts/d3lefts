import GEMixSign

/-! Lemma 5.4 (`lem:condmean`, conditional mean). The one-query algorithm is represented by
its Gram matrix against the branch vectors, `Q_ab = ⟨a,ψ_a| M |b,ψ_b⟩`: Hermitian with
`0 ≤ ⟨z, Q z⟩ ≤ ∑_a π_a |z_a|²` (this is `0 ⪯ M ⪯ I` with `‖ψ_a‖² = π_a`), and the acceptance
on a sign vector `x` is `g(x) = ⟨Φ_x, M Φ_x⟩ = ∑_{a,b} x_a x_b Re Q_ab`. For a class map `cls`
(classes of `ℓ(a)` modulo `Λ`), `G(z) = ∑_c ⟨φ_c, M φ_c⟩` with `φ_c = ∑_{a ∈ c} z_a |a⟩|ψ_a⟩`.
We prove: `E[g | x_S, w] = G_κ(ε(w))`; `G ∈ [0,1]` on sign vectors; and
`|G(z) - G(z')|² ≤ 4 π(D)` with `D = {a : z_a ≠ z'_a}`. -/

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval

section Block
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- Gram matrix of a one-query algorithm against weights `pw = π`: Hermitian with
`0 ≤ ⟨z, Q z⟩ ≤ ∑_a π_a |z_a|²`. -/
structure IsPiEffect (Q : ι → ι → ℂ) (pw : ι → ℝ) : Prop where
  herm : ∀ a b, Q b a = star (Q a b)
  nonneg : ∀ z : ι → ℂ, 0 ≤ (qform Q z).re
  le : ∀ z : ι → ℂ, (qform Q z).re ≤ ∑ a, pw a * ‖z a‖ ^ 2

/-- Acceptance on a real input vector, `g(x) = ∑_{a,b} x_a x_b Re Q_ab`. -/
noncomputable def accept (Q : ι → ι → ℂ) (x : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, x a * x b * (Q a b).re

/-- `G(z) = ∑_c ⟨φ_c, M φ_c⟩`, the class-diagonal part of the acceptance. -/
noncomputable def blockG (cls : ι → K) (Q : ι → ι → ℂ) (z : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, (if cls a = cls b then z a * z b * (Q a b).re else 0)

/-- The restriction `φ_c` of a real vector to the class `c`, as a complex vector. -/
noncomputable def restrictC (cls : ι → K) (z : ι → ℝ) (c : K) : ι → ℂ :=
  fun a => (((if cls a = c then z a else 0 : ℝ)) : ℂ)

theorem qform_real (Q : ι → ι → ℂ) (x : ι → ℝ) :
    (qform Q (fun a => ((x a : ℝ) : ℂ))).re = ∑ a, ∑ b, x a * x b * (Q a b).re := by
  unfold qform
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro b _
  exact term_real (x a) (x b) (Q a b)

theorem class_pair (cls : ι → K) (za zb X : ℝ) (a b : ι) :
    (∑ c, (if cls a = c then za else 0) * (if cls b = c then zb else 0) * X) =
      if cls a = cls b then za * zb * X else 0 := by
  rw [Finset.sum_eq_single (cls a)]
  · by_cases h : cls a = cls b
    · rw [if_pos rfl, if_pos h.symm, if_pos h]
    · rw [if_pos rfl, if_neg (Ne.symm h), if_neg h]
      ring
  · intro c _ hc
    rw [if_neg (Ne.symm hc)]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `G(z) = ∑_c ⟨φ_c, M φ_c⟩`. -/
theorem blockG_eq_sum (cls : ι → K) (Q : ι → ι → ℂ) (z : ι → ℝ) :
    blockG cls Q z = ∑ c, (qform Q (restrictC cls z c)).re := by
  have h : ∀ c, (qform Q (restrictC cls z c)).re =
      ∑ a, ∑ b, (if cls a = c then z a else 0) * (if cls b = c then z b else 0) * (Q a b).re :=
    fun c => qform_real Q (fun a => if cls a = c then z a else 0)
  simp only [h]
  unfold blockG
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [class_pair]

theorem norm_restrictC_sq (cls : ι → K) (z : ι → ℝ) (c : K) (a : ι) :
    ‖restrictC cls z c a‖ ^ 2 = if cls a = c then z a ^ 2 else 0 := by
  unfold restrictC
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  split_ifs <;> simp

theorem blockG_nonneg {Q : ι → ι → ℂ} {pw : ι → ℝ} (hQ : IsPiEffect Q pw) (cls : ι → K)
    (z : ι → ℝ) : 0 ≤ blockG cls Q z := by
  rw [blockG_eq_sum]
  exact Finset.sum_nonneg (fun c _ => hQ.nonneg _)

theorem blockG_le {Q : ι → ι → ℂ} {pw : ι → ℝ} (hQ : IsPiEffect Q pw) (cls : ι → K)
    (z : ι → ℝ) : blockG cls Q z ≤ ∑ a, pw a * z a ^ 2 := by
  rw [blockG_eq_sum]
  calc ∑ c, (qform Q (restrictC cls z c)).re ≤
        ∑ c, ∑ a, pw a * ‖restrictC cls z c a‖ ^ 2 :=
        Finset.sum_le_sum (fun c _ => hQ.le _)
    _ = ∑ a, pw a * z a ^ 2 := by
        simp only [norm_restrictC_sq]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.mul_sum]
        congr 1
        simp

/-- **`G ∈ [0,1]`** on sign vectors when `∑ π = 1`. -/
theorem blockG_mem_unit {Q : ι → ι → ℂ} {pw : ι → ℝ} (hQ : IsPiEffect Q pw)
    (hpw1 : ∑ a, pw a = 1) (cls : ι → K) (z : ι → ℝ) (hz : ∀ a, z a * z a = 1) :
    0 ≤ blockG cls Q z ∧ blockG cls Q z ≤ 1 := by
  refine ⟨blockG_nonneg hQ cls z, ?_⟩
  have h := blockG_le hQ cls z
  have e : ∑ a, pw a * z a ^ 2 = ∑ a, pw a := by
    apply Finset.sum_congr rfl; intro a _
    rw [sq, hz, mul_one]
  linarith

/-- The centered class-diagonal bilinear form `⟨u, (Q_bd - π/2) v⟩`. -/
noncomputable def bil (cls : ι → K) (Q : ι → ι → ℂ) (pw : ι → ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, ((if cls a = cls b then (Q a b).re else 0) - (if a = b then pw a / 2 else 0)) *
    u a * v b

theorem bil_self (cls : ι → K) (Q : ι → ι → ℂ) (pw : ι → ℝ) (u : ι → ℝ) :
    bil cls Q pw u u = blockG cls Q u - (1 / 2) * ∑ a, pw a * u a ^ 2 := by
  unfold bil blockG
  have h : ∀ a, (∑ b, ((if cls a = cls b then (Q a b).re else 0) -
      (if a = b then pw a / 2 else 0)) * u a * u b) =
      (∑ b, (if cls a = cls b then u a * u b * (Q a b).re else 0)) - (1 / 2) * (pw a * u a ^ 2) := by
    intro a
    have h1 : ∀ b, ((if cls a = cls b then (Q a b).re else 0) -
        (if a = b then pw a / 2 else 0)) * u a * u b =
        (if cls a = cls b then u a * u b * (Q a b).re else 0) -
          (if a = b then pw a / 2 * u a * u b else 0) := by
      intro b
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem bil_symm {Q : ι → ι → ℂ} {pw : ι → ℝ} (hQ : IsPiEffect Q pw) (cls : ι → K)
    (u v : ι → ℝ) : bil cls Q pw u v = bil cls Q pw v u := by
  unfold bil
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have hre : (Q b a).re = (Q a b).re := by
    rw [hQ.herm a b, Complex.star_def, Complex.conj_re]
  by_cases h1 : cls b = cls a
  · by_cases h2 : b = a
    · subst h2
      ring
    · rw [if_pos h1, if_pos h1.symm, if_neg h2, if_neg (Ne.symm h2), hre]
      ring
  · have h2 : b ≠ a := fun h => h1 (by rw [h])
    rw [if_neg h1, if_neg (Ne.symm h1), if_neg h2, if_neg (Ne.symm h2)]
    ring

theorem bil_polar (cls : ι → K) (Q : ι → ι → ℂ) (pw : ι → ℝ) (u v : ι → ℝ) (lam : ℝ) :
    bil cls Q pw (fun a => lam * u a + v a) (fun a => lam * u a + v a) -
      bil cls Q pw (fun a => lam * u a - v a) (fun a => lam * u a - v a) =
      2 * lam * (bil cls Q pw u v + bil cls Q pw v u) := by
  unfold bil
  beta_reduce
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  ring

theorem bil_diff (cls : ι → K) (Q : ι → ι → ℂ) (pw : ι → ℝ) (z z' : ι → ℝ) :
    bil cls Q pw z z - bil cls Q pw z' z' =
      (bil cls Q pw (fun a => z a - z' a) (fun a => z a + z' a) +
        bil cls Q pw (fun a => z a + z' a) (fun a => z a - z' a)) / 2 := by
  unfold bil
  beta_reduce
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro b _
  ring

theorem bil_self_abs {Q : ι → ι → ℂ} {pw : ι → ℝ} (hQ : IsPiEffect Q pw) (cls : ι → K)
    (u : ι → ℝ) : |bil cls Q pw u u| ≤ (1 / 2) * ∑ a, pw a * u a ^ 2 := by
  rw [bil_self, abs_le]
  have h0 := blockG_nonneg hQ cls u
  have h1 := blockG_le hQ cls u
  constructor <;> linarith

/-- Polarization bound: `4λ |B(u,v)| ≤ λ² ‖u‖²_π + ‖v‖²_π` for `λ > 0`. -/
theorem bil_cross_bound {Q : ι → ι → ℂ} {pw : ι → ℝ} (hQ : IsPiEffect Q pw)
    (cls : ι → K) (u v : ι → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    4 * lam * |bil cls Q pw u v| ≤
      lam ^ 2 * ∑ a, pw a * u a ^ 2 + ∑ a, pw a * v a ^ 2 := by
  have hp := bil_polar cls Q pw u v lam
  rw [bil_symm hQ cls v u] at hp
  have h1 := bil_self_abs hQ cls (fun a => lam * u a + v a)
  have h2 := bil_self_abs hQ cls (fun a => lam * u a - v a)
  beta_reduce at h1 h2
  rw [abs_le] at h1 h2
  have hsum : (1 / 2) * (∑ a, pw a * (lam * u a + v a) ^ 2) +
      (1 / 2) * (∑ a, pw a * (lam * u a - v a) ^ 2) =
      lam ^ 2 * ∑ a, pw a * u a ^ 2 + ∑ a, pw a * v a ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    ring
  have k1 : 4 * lam * bil cls Q pw u v ≤
      lam ^ 2 * ∑ a, pw a * u a ^ 2 + ∑ a, pw a * v a ^ 2 := by
    linarith [h1.1, h1.2, h2.1, h2.2]
  have k2 : -(4 * lam * bil cls Q pw u v) ≤
      lam ^ 2 * ∑ a, pw a * u a ^ 2 + ∑ a, pw a * v a ^ 2 := by
    linarith [h1.1, h1.2, h2.1, h2.2]
  rcases abs_cases (bil cls Q pw u v) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    exact k1
  · rw [h]
    linarith

/-- **Lemma 5.4, Lipschitz bound.** For sign vectors `z, z'` and `∑ π = 1`,
`|G(z) - G(z')|² ≤ 4 π(D)`, `D = {a : z_a ≠ z'_a}`. -/
theorem blockG_lipschitz {Q : ι → ι → ℂ} {pw : ι → ℝ} (hQ : IsPiEffect Q pw)
    (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1) (cls : ι → K) (z z' : ι → ℝ)
    (hz : ∀ a, z a * z a = 1) (hz' : ∀ a, z' a * z' a = 1) :
    (blockG cls Q z - blockG cls Q z') ^ 2 ≤
      4 * ∑ a ∈ Finset.univ.filter (fun a => z a ≠ z' a), pw a := by
  have hsq : ∀ a, pw a * z a ^ 2 = pw a * z' a ^ 2 := by
    intro a
    rw [sq, sq, hz, hz']
  have hdelta : blockG cls Q z - blockG cls Q z' =
      bil cls Q pw (fun a => z a - z' a) (fun a => z a + z' a) := by
    have e := bil_diff cls Q pw z z'
    rw [bil_symm hQ cls (fun a => z a + z' a) (fun a => z a - z' a), bil_self, bil_self] at e
    have hs : ∑ a, pw a * z a ^ 2 = ∑ a, pw a * z' a ^ 2 :=
      Finset.sum_congr rfl (fun a _ => hsq a)
    rw [hs] at e
    linarith
  have hu2 : ∑ a, pw a * (z a - z' a) ^ 2 =
      4 * ∑ a ∈ Finset.univ.filter (fun a => z a ≠ z' a), pw a := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    by_cases h : z a = z' a
    · rw [if_neg (not_not.mpr h), h, sub_self]
      ring
    · rw [if_pos h]
      have hz'a : z' a = -z a := by
        have h1 : (z a - z' a) * (z a + z' a) = 0 := by nlinarith [hz a, hz' a]
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd (by linarith) h
        · linarith
      rw [hz'a, show (z a - -z a) ^ 2 = 4 * (z a * z a) by ring, hz a]
      ring
  have hv2 : ∑ a, pw a * (z a + z' a) ^ 2 ≤ 4 := by
    calc ∑ a, pw a * (z a + z' a) ^ 2 ≤ ∑ a, pw a * 4 := by
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (hpw a)
          nlinarith [hz a, hz' a, sq_nonneg (z a - z' a)]
      _ = 4 := by rw [← Finset.sum_mul, hpw1, one_mul]
  have hp0 : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a => z a ≠ z' a), pw a :=
    Finset.sum_nonneg (fun a _ => hpw a)
  rw [hdelta]
  set d := bil cls Q pw (fun a => z a - z' a) (fun a => z a + z' a) with hd
  set p := ∑ a ∈ Finset.univ.filter (fun a => z a ≠ z' a), pw a with hpdef
  by_cases hd0 : d = 0
  · rw [hd0]
    nlinarith
  · have hpos : 0 < |d| := abs_pos.mpr hd0
    have hne : |d| ≠ 0 := hpos.ne'
    have hb := bil_cross_bound hQ cls (fun a => z a - z' a) (fun a => z a + z' a)
      (2 / |d|) (by positivity)
    beta_reduce at hb
    rw [← hd, hu2] at hb
    have e1 : 4 * (2 / |d|) * |d| = 8 := by field_simp <;> ring
    have e2 : (2 / |d|) ^ 2 * (4 * p) = 16 * p / |d| ^ 2 := by field_simp <;> ring
    rw [e1, e2] at hb
    have h3 : 4 ≤ 16 * p / |d| ^ 2 := by linarith
    rw [le_div_iff₀ (by positivity)] at h3
    rw [← sq_abs]
    linarith

end Block

section CondMean
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] quotFintype

open Classical

/-- Acceptance under the piece with translation signs `σ`, at secret `s`. -/
noncomputable def pieceAccept (ℓ : ι → V) (σ : ι → ℝ) (Q : ι → ι → ℂ) (s : AddChar V ℂ) : ℝ :=
  accept Q (coord ℓ σ s)

theorem sign_avg (L : Submodule (ZMod 2) V) (d : V ⧸ L) :
    (∑ t : AddChar (V ⧸ L) ℂ, sign t d) / (Fintype.card (V ⧸ L) : ℝ) =
      if d = 0 then 1 else 0 := by
  have h := polynomial_mean (fun y : V ⧸ L => binary_add_self_zero y)
    (fun z : V ⧸ L => if z = d then (1 : ℝ) else 0)
  have hp : ∀ t : AddChar (V ⧸ L) ℂ,
      polynomial univ (fun z : V ⧸ L => if z = d then (1 : ℝ) else 0) t = sign t d := by
    intro t
    unfold polynomial
    simp
  simp only [hp] at h
  rw [h]
  by_cases h0 : d = 0
  · rw [if_pos h0.symm, if_pos h0]
  · rw [if_neg (Ne.symm h0), if_neg h0]

theorem quot_add_eq_zero (L : Submodule (ZMod 2) V) (c c' : V ⧸ L) : c + c' = 0 ↔ c = c' := by
  constructor
  · intro h
    have e : c = c + (c' + c') := by rw [binary_add_self_zero, add_zero]
    rw [e, ← add_assoc, h, zero_add]
  · intro h
    rw [h, binary_add_self_zero]

/-- **Lemma 5.4, conditional mean (coordinate form).** For a piece `σ`, a transcript `s₀` and
`Λ = L`, the posterior mean of `g` is the class-diagonal acceptance at the actual coordinate
signs: `E[g | x_S, w] = ∑_{a ~ b} x_a x_b Re Q_ab`. -/
theorem cond_mean (L : Submodule (ZMod 2) V) (ℓ : ι → V) (σ : ι → ℝ) (Q : ι → ι → ℂ)
    (s0 : AddChar V ℂ) :
    postMean L (pieceAccept ℓ σ Q) s0 =
      blockG (fun a => (Submodule.Quotient.mk (ℓ a) : V ⧸ L)) Q (coord ℓ σ s0) := by
  unfold postMean pieceAccept accept blockG
  have hterm : ∀ (t : AddChar (V ⧸ L) ℂ) (a b : ι),
      coord ℓ σ (post L s0 t) a * coord ℓ σ (post L s0 t) b * (Q a b).re =
        coord ℓ σ s0 a * coord ℓ σ s0 b * (Q a b).re *
          sign t ((Submodule.Quotient.mk (ℓ a) : V ⧸ L) + Submodule.Quotient.mk (ℓ b)) := by
    intro t a b
    unfold coord
    rw [sign_post, sign_post, ← Nightfall.StructuralInformation.T2UniformParseval.sign_mul
      (fun y : V ⧸ L => binary_add_self_zero y) t]
    ring
  simp only [hterm]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.mul_sum, mul_div_assoc, sign_avg]
  simp only [quot_add_eq_zero]
  split_ifs <;> ring

/-- Within a piece (`σ_j ≠ 0`), the secrets consistent with the reads `x_S` are exactly the
posterior secrets `post Λ s₀ t`, `Λ = span ℓ(S)`. -/
theorem piece_posterior (ℓ : ι → V) (σ : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1) (S : Finset ι)
    (s0 s : AddChar V ℂ) :
    (∃ t, post (Submodule.span (ZMod 2) (ℓ '' (S : Set ι))) s0 t = s) ↔
      ∀ j ∈ S, coord ℓ σ s j = coord ℓ σ s0 j := by
  have hspan : Submodule.span (ZMod 2) (ℓ '' (S : Set ι)) =
      Submodule.span (ZMod 2) ((S.image ℓ : Finset V) : Set V) := by
    rw [Finset.coe_image]
  rw [hspan, posterior_eq_transcript_class]
  have hval : ∀ (r : AddChar V ℂ) (v : V), (r v : ℂ) = ((sign r v : ℝ) : ℂ) := by
    intro r v
    rcases char_sign (fun y => binary_add_self_zero y) r v with h | h <;> rw [h] <;> simp [sign, h]
  constructor
  · intro h j hj
    unfold coord
    have := h (ℓ j) (Finset.mem_image_of_mem ℓ hj)
    unfold sign
    rw [this]
  · intro h u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have h1 := h j hj
    unfold coord at h1
    have h2 : sign s (ℓ j) = sign s0 (ℓ j) := by
      calc sign s (ℓ j) = σ j * (σ j * sign s (ℓ j)) := by rw [← mul_assoc, hσ, one_mul]
        _ = σ j * (σ j * sign s0 (ℓ j)) := by rw [h1]
        _ = sign s0 (ℓ j) := by rw [← mul_assoc, hσ, one_mul]
    rw [hval s, hval s0, h2]

/-- **Lemma 5.4, conditional mean (decoded form).** Let `rep` choose a representative per
class (`rep a = rep b` when `a ~ b`, `rep a ~ a`) and `T a ⊆ S` with
`∑_{T a} ℓ = ℓ a + ℓ (rep a)`. With `κ_a = ∏_{T a} x_j` (from the transcript) and
`ε_a = σ_a σ_{rep a} ∏_{T a} σ_j` (from the piece), `E[g | x_S, w] = G_κ(ε(w))`, i.e.
`blockG` at `ε κ`. -/
theorem cond_mean_decoded (L : Submodule (ZMod 2) V) (ℓ : ι → V) (σ : ι → ℝ)
    (hσ : ∀ a, σ a * σ a = 1) (Q : ι → ι → ℂ) (s0 : AddChar V ℂ) (rep : ι → ι)
    (hrep : ∀ a b, (Submodule.Quotient.mk (ℓ a) : V ⧸ L) = Submodule.Quotient.mk (ℓ b) →
      rep a = rep b)
    (T : ι → Finset ι) (hT : ∀ a, ∑ j ∈ T a, ℓ j = ℓ a + ℓ (rep a)) :
    postMean L (pieceAccept ℓ σ Q) s0 =
      blockG (fun a => (Submodule.Quotient.mk (ℓ a) : V ⧸ L)) Q
        (fun a => (σ a * σ (rep a) * ∏ j ∈ T a, σ j) * ∏ j ∈ T a, coord ℓ σ s0 j) := by
  rw [cond_mean]
  have hx2 : ∀ a, coord ℓ σ s0 a * coord ℓ σ s0 a = 1 := by
    intro a
    rw [decoded_self, hσ]
  have hk2 : ∀ a, (∏ j ∈ T a, coord ℓ σ s0 j) * ∏ j ∈ T a, coord ℓ σ s0 j = 1 := by
    intro a
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun j _ => hx2 j)
  have hek : ∀ a, (σ a * σ (rep a) * ∏ j ∈ T a, σ j) * ∏ j ∈ T a, coord ℓ σ s0 j =
      coord ℓ σ s0 a * coord ℓ σ s0 (rep a) := by
    intro a
    rw [← sign_decoding ℓ σ s0 a (rep a) (T a) (hT a)]
    calc coord ℓ σ s0 a * coord ℓ σ s0 (rep a) * (∏ j ∈ T a, coord ℓ σ s0 j) *
          ∏ j ∈ T a, coord ℓ σ s0 j =
        coord ℓ σ s0 a * coord ℓ σ s0 (rep a) *
          ((∏ j ∈ T a, coord ℓ σ s0 j) * ∏ j ∈ T a, coord ℓ σ s0 j) := by ring
      _ = coord ℓ σ s0 a * coord ℓ σ s0 (rep a) := by rw [hk2, mul_one]
  unfold blockG
  beta_reduce
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases h : (Submodule.Quotient.mk (ℓ a) : V ⧸ L) = Submodule.Quotient.mk (ℓ b)
  · rw [if_pos h, if_pos h, hek a, hek b, hrep a b h]
    calc coord ℓ σ s0 a * coord ℓ σ s0 b * (Q a b).re =
        coord ℓ σ s0 a * coord ℓ σ s0 b * (Q a b).re * 1 := by ring
      _ = coord ℓ σ s0 a * coord ℓ σ s0 b * (Q a b).re *
          (coord ℓ σ s0 (rep b) * coord ℓ σ s0 (rep b)) := by rw [hx2]
      _ = coord ℓ σ s0 a * coord ℓ σ s0 (rep b) * (coord ℓ σ s0 b * coord ℓ σ s0 (rep b)) *
          (Q a b).re := by ring
  · rw [if_neg h, if_neg h]

end CondMean

end Nightfall.GEv6.Mix
