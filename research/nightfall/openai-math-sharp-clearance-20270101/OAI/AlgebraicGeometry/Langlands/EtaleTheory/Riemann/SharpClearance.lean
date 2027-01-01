module
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralOptimizedBound
@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralMomentRecovery

def loss (a : ℝ) := (a-1-Real.log a)/(a-1)^2

theorem loss_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ loss a :=
  div_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos ha)) (sq_nonneg _)

theorem loss_compare {a t : ℝ} (ha : 0 < a) (hu : a < 1) (ht : a ≤ t) :
    t-1-Real.log t ≤ loss a * (t-1)^2 := by
  let f := fun b x : ℝ => (b-1)*x - Real.log (1+(b-1)*x)
  let F := fun x : ℝ => f a x * (t-1)^2 - f t x * (a-1)^2
  have pos (b x : ℝ) (hb : 0 < b) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < 1+(b-1)*x := by
    rcases hx with ⟨l,r⟩
    rcases eq_or_lt_of_le l with e|e
    · simp [← e]
    · nlinarith [mul_pos hb e]
  have df (b x : ℝ) (hb : 0 < b) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (f b) ((b-1)^2*x/(1+(b-1)*x)) x := by
    have h := (hasDerivAt_id' x).const_mul (b-1)
    have h' := h.sub ((h.const_add 1).log (pos b x hb hx).ne')
    convert h' using 1
    field_simp [(pos b x hb hx).ne']
    ring
  have der (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt F ((a-1)^2*(t-1)^2*x^2*(t-a)/((1+(a-1)*x)*(1+(t-1)*x))) x := by
    have h := ((df a x ha hx).mul_const ((t-1)^2)).sub
      ((df t x (ha.trans_le ht) hx).mul_const ((a-1)^2))
    convert h using 1
    field_simp [(pos a x ha hx).ne',(pos t x (ha.trans_le ht) hx).ne']
    ring
  have mono : MonotoneOn F (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(der x (interior_subset hx)).deriv]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg _)) (sub_nonneg.mpr ht)) (mul_pos (pos a x ha (interior_subset hx))
        (pos t x (ha.trans_le ht) (interior_subset hx))).le
  have h := mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [F,f,show 1+(a-1)=a by ring,show 1+(t-1)=t by ring] at h
  rw [loss,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne))]
  linarith

theorem factor_floor (w : ℂ) {a : ℝ} (ha : 0 < a) (hu : a < 1)
    (ht : a ≤ ‖(1:ℂ)-w‖) :
    Real.exp (-(loss a)*‖w‖^2) ≤ ‖regularizedFactor w‖ := by
  have h := loss_compare ha hu ht
  have norm : (‖(1:ℂ)-w‖ - 1)^2 ≤ ‖w‖^2 := by
    have x := abs_norm_sub_norm_le ((1:ℂ)-w) 1
    rw [norm_one,sub_right_comm,sub_self,zero_sub,norm_neg] at x
    simpa using pow_le_pow_left₀ (abs_nonneg _) x 2
  have eq : ‖(1:ℂ)-w‖^2 = 1-2*w.re+‖w‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  unfold regularizedFactor
  rw [norm_mul,Complex.norm_exp,← Real.exp_log (ha.trans_le ht),← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left norm (loss_nonneg ha)]

theorem factor_equality {a : ℝ} (ha : 0 < a) (hu : a < 1) :
    Real.exp (-(loss a)*‖((1-a : ℝ) : ℂ)‖^2) =
      ‖regularizedFactor ((1-a : ℝ) : ℂ)‖ := by
  unfold regularizedFactor
  rw [norm_mul,Complex.norm_exp,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hu),show (1:ℂ)-((1-a : ℝ) : ℂ) = (a:ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  conv => rhs; lhs; rw [← Real.exp_log ha]
  rw [← Real.exp_add]
  congr 1
  unfold loss
  rw [show (1-a)^2 = (a-1)^2 by ring,neg_mul,div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hu.ne))]
  ring

theorem clearance_factor {R δ : ℝ} (hr : 0 < R) (hd : 0 < δ) (z u : ℂ)
    (hz : ‖z‖ ≤ R) (clear : u ≠ 0 → δ ≤ ‖u⁻¹-z‖) :
    Real.exp (-(loss (δ/(R+δ)))*R^2*‖u‖^2) ≤ ‖regularizedFactor (z*u)‖ := by
  have hp := add_pos hr hd
  have ha := div_pos hd hp
  have hu : δ/(R+δ) < 1 := (div_lt_one hp).mpr (by linarith)
  have dist : δ*‖u‖ ≤ ‖(1:ℂ)-z*u‖ := by
    by_cases h : u = 0
    · simp [h]
    have h1 := mul_le_mul_of_nonneg_right (clear h) (norm_nonneg u)
    rwa [← norm_mul,sub_mul,inv_mul_cancel₀ h] at h1
  have lo : δ/(R+δ) ≤ ‖(1:ℂ)-z*u‖ := by
    have h := norm_sub_norm_le (1:ℂ) (z*u)
    rw [norm_one,norm_mul] at h
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left dist hr.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (norm_nonneg u)) hd.le,
      mul_le_mul_of_nonneg_left h hd.le]
  apply le_trans _ (factor_floor _ ha hu lo)
  rw [Real.exp_le_exp,norm_mul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _)) (neg_nonpos.mpr (loss_nonneg ha))

theorem clearance_partial {α : Type*} (s : Finset α) (u : α → ℂ) (z : ℂ)
    {R δ B : ℝ} (hr : 0 < R) (hd : 0 < δ) (hz : ‖z‖ ≤ R)
    (clear : ∀ j, u j ≠ 0 → δ ≤ ‖(u j)⁻¹-z‖) (hB : ∑ j ∈ s, ‖u j‖^2 ≤ B) :
    Real.exp (-(loss (δ/(R+δ)))*R^2*B) ≤ ‖∏ j ∈ s, regularizedFactor (z*u j)‖ := by
  rw [norm_prod]
  apply le_trans _ (Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le)
    (fun j _ => clearance_factor hr hd z (u j) hz (clear j)))
  rw [← Real.exp_sum,← Finset.mul_sum,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left hB (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (loss_nonneg (div_pos hd (add_pos hr hd)))) (sq_nonneg _))

theorem clearance_limit {α : Type*} (u : α → ℂ) (z D : ℂ)
    {R δ B : ℝ} (hr : 0 < R) (hd : 0 < δ) (hz : ‖z‖ ≤ R)
    (clear : ∀ j, u j ≠ 0 → δ ≤ ‖(u j)⁻¹-z‖)
    (hs : Summable (fun j => ‖u j‖^2)) (hB : ∑' j, ‖u j‖^2 ≤ B)
    (hD : HasProd (fun j => regularizedFactor (z*u j)) D) :
    Real.exp (-(loss (δ/(R+δ)))*R^2*B) ≤ ‖D‖ := by
  apply ge_of_tendsto hD.norm
  exact Filter.Eventually.of_forall (fun s => clearance_partial s u z hr hd hz clear
    ((hs.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans hB))

theorem attained {R δ : ℝ} (hr : 0 < R) (hd : 0 < δ) :
    ∃ z u : ℂ, ‖z‖ = R ∧ u ≠ 0 ∧ ‖u⁻¹-z‖ = δ ∧
      Real.exp (-(loss (δ/(R+δ)))*R^2*‖u‖^2) = ‖regularizedFactor (z*u)‖ := by
  have hp := add_pos hr hd
  have ha := div_pos hd hp
  have hu : δ/(R+δ) < 1 := (div_lt_one hp).mpr (by linarith)
  let z : ℂ := R
  let u : ℂ := ((R+δ : ℝ) : ℂ)⁻¹
  have hz : ‖z‖ = R := by simp [z,Complex.norm_real,abs_of_pos hr]
  have nz : ((R+δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨z,u,hz,inv_ne_zero nz,?_,?_⟩
  · simp [u,z,Complex.norm_real,abs_of_pos hd]
  · have eq : z*u = ((1-δ/(R+δ) : ℝ) : ℂ) := by
      change (R:ℂ) * ((R+δ : ℝ) : ℂ)⁻¹ = _
      rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one]
      field_simp
      push_cast
      ring
    have h := factor_equality ha hu
    rw [← eq,norm_mul,mul_pow,hz] at h
    rw [mul_assoc]
    exact h

theorem strict_margin (a b : ℕ → ℂ) (D P : ℂ) (M : ℕ)
    (Cs qs Cr qr E : ℝ) (hCs : 0 ≤ Cs) (hCr : 0 ≤ Cr)
    (hqs : 0 ≤ qs) (hqs1 : qs < 1) (hqr : 0 ≤ qr) (hqr1 : qr < 1)
    (haS : ∀ n, ‖a n‖ ≤ Cs*qs^n) (haR : ∀ n, ‖a n‖ ≤ Cr*qr^n)
    (hb : (∑ k ∈ Finset.range (M+1), ‖b k‖) ≤ Real.exp E-1)
    (hD : HasSum a D)
    (hP : P = (∑ n ∈ Finset.range (M+1), a n) +
        ∑ n ∈ Finset.range (M+1), conv a b n)
    {α : Type*} (u : α → ℂ) (z : ℂ) {R δ B : ℝ}
    (hr : 0 < R) (hd : 0 < δ) (hz : ‖z‖ ≤ R)
    (clear : ∀ j, u j ≠ 0 → δ ≤ ‖(u j)⁻¹-z‖)
    (hs : Summable (fun j => ‖u j‖^2)) (hB : ∑' j, ‖u j‖^2 ≤ B)
    (prod : HasProd (fun j => regularizedFactor (z*u j)) D)
    (small : (Cs/(1-qs))*(Real.exp E-1)+Cr*qr^(M+1)/(1-qr) <
      Real.exp (-(loss (δ/(R+δ)))*R^2*B)) : ‖P-D‖ < ‖D‖ :=
  lt_of_le_of_lt (optimized_finite_noisy_bound a b D P M Cs qs Cr qr E hCs hCr hqs hqs1 hqr hqr1
    haS haR hb hD hP) (lt_of_lt_of_le small (clearance_limit u z D hr hd hz clear hs hB prod))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.SpectralMomentRecovery
