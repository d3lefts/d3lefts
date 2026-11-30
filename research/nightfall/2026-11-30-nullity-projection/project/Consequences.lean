import TensorLocality

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section

def clip01 (x : ℝ) := max 0 (min 1 x)

theorem clip_distance (x y : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) :
    |x-clip01 y|≤|x-y| := by
  rcases le_or_gt y 0 with h | h
  · have he : clip01 y=0 := by simp [clip01,min_eq_right (h.trans (by norm_num)),max_eq_left h]
    rw [he,sub_zero,abs_of_nonneg hx.1,abs_of_nonneg (by linarith : 0≤x-y)]
    linarith
  · rcases le_or_gt y 1 with h1 | h1
    · simp [clip01,min_eq_right h1,max_eq_right h.le]
    · have he : clip01 y=1 := by simp [clip01,min_eq_left h1.le]
      rw [he,abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (by linarith [hx.2] : x-y≤0)]
      linarith

theorem clip_squared_loss (x y : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) :
    (x-clip01 y)^2≤(x-y)^2 := by
  have h := clip_distance x y hx
  nlinarith [abs_nonneg (x-clip01 y),abs_nonneg (x-y),
    sq_abs (x-clip01 y),sq_abs (x-y)]

/-- Equation (clipamp) of v1: no assumption on the estimated vector norm. -/
theorem amplitude_clip {E : Type*} [NormedAddCommGroup E]
    (f g : E) (hf : ‖f‖≤1) :
    |‖f‖^2-min 1 (‖g‖^2)|≤2*‖f-g‖ := by
  have hrev := abs_norm_sub_norm_le f g
  have hn := norm_nonneg f
  have hm := norm_nonneg g
  rcases le_or_gt ‖g‖ 1 with hg | hg
  · have hg2 : ‖g‖^2≤1 := by nlinarith
    rw [min_eq_right hg2,show ‖f‖^2-‖g‖^2=(‖f‖-‖g‖)*(‖f‖+‖g‖) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0≤‖f‖+‖g‖)]
    exact (mul_le_mul_of_nonneg_right hrev (by positivity)).trans
      (by nlinarith [norm_nonneg (f-g)])
  · have hg2 : 1≤‖g‖^2 := by nlinarith
    have hf2 : ‖f‖^2≤1 := by nlinarith
    rw [min_eq_left hg2,abs_of_nonpos (sub_nonpos.mpr hf2)]
    rw [abs_of_nonpos (by linarith : ‖f‖-‖g‖≤0)] at hrev
    nlinarith

theorem amplitude_clip_squared {E : Type*} [NormedAddCommGroup E]
    (f g : E) (hf : ‖f‖≤1) :
    (‖f‖^2-min 1 (‖g‖^2))^2≤4*‖f-g‖^2 := by
  have h := amplitude_clip f g hf
  nlinarith [abs_nonneg (‖f‖^2-min 1 (‖g‖^2)),norm_nonneg (f-g),
    sq_abs (‖f‖^2-min 1 (‖g‖^2))]

/-- Pointwise covariance-tail Pythagoras. The actual orthogonal
projection is a linear map with the stated orthogonal decomposition. -/
theorem orthogonal_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (hP : ∀ x, P(P x)=P x)
    (horth : ∀ x y, inner ℝ (P x) (y-P y)=0)
    (f g μ : E) (hg : P g=g) :
    ‖f-(g+(μ-P μ))‖^2=‖P f-g‖^2+‖(f-P f)-(μ-P μ)‖^2 := by
  have he : f-(g+(μ-P μ))=(P f-g)+((f-P f)-(μ-P μ)) := by abel
  rw [he, norm_add_sq_real]
  have hinner : inner ℝ (P f-g) ((f-P f)-(μ-P μ))=0 := by
    rw [← hg,← map_sub]
    simp [inner_sub_right,horth]
  rw [hinner]
  ring

section Laws
variable {X : Type*} [Fintype X]

structure Law (X : Type*) [Fintype X] where
  weight : X → ℝ
  nonneg : ∀ x,0≤weight x
  mass : ∑ x,weight x=1

def expect (μ : Law X) (f : X → ℝ) : ℝ := ∑ x,μ.weight x*f x

theorem expect_mono (μ : Law X) (f g : X → ℝ) (h : ∀ x,f x≤g x) :
    expect μ f≤expect μ g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))

theorem expect_smul (μ : Law X) (c : ℝ) (f : X → ℝ) :
    expect μ (fun x=>c*f x)=c*expect μ f := by
  rw [expect,expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem expect_clipped_risk (μ : Law X) (f g : X → ℝ)
    (hf : ∀ x, f x∈Set.Icc (0:ℝ) 1) :
    expect μ (fun x=>(f x-clip01 (g x))^2)≤expect μ (fun x=>(f x-g x)^2) :=
  expect_mono μ _ _ (fun x=>clip_squared_loss (f x) (g x) (hf x))

/-- Distribution transfer once the normalized degree-2d loss has been
identified as an admissible discrepancy test. The test-degree proof and
the uniform-source estimator composition are distinct obligations. -/
theorem normalized_loss_transfer (μ ν : Law X) (f g : X → ℝ) (C η Δ : ℝ)
    (hC : 0<C) (hf : ∀ x, f x∈Set.Icc (0:ℝ) 1)
    (hμ : expect μ (fun x=>(f x-g x)^2)≤η)
    (hΔ : |expect ν (fun x=>(f x-g x)^2/C) -
      expect μ (fun x=>(f x-g x)^2/C)|≤Δ) :
    expect ν (fun x=>(f x-clip01 (g x))^2)≤η+C*Δ := by
  have he (λ : Law X) :
      expect λ (fun x=>(f x-g x)^2/C)=
        expect λ (fun x=>(f x-g x)^2)/C := by
    simp only [expect,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,he,← sub_div] at hΔ
  have h := (abs_le.mp hΔ).2
  have h' := (div_le_iff₀ hC).1 h
  exact (expect_clipped_risk ν f g hf).trans (by linarith)

theorem dominated_risk (μ ν : Law X) (loss : X → ℝ) (D η : ℝ)
    (hD : 0≤D) (hloss : ∀ x,0≤loss x)
    (hdom : ∀ x,ν.weight x≤D*μ.weight x) (hμ : expect μ loss≤η) :
    expect ν loss≤D*η := by
  calc
    _ ≤ ∑ x,(D*μ.weight x)*loss x := by
      exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hdom x) (hloss x))
    _ = D*expect μ loss := by simp [expect,Finset.mul_sum,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hμ hD

/-- TV bound from the finite positive excess mass, equivalent to the
event-supremum convention once the TV identity is supplied. -/
def tvPositive (μ ν : Law X) : ℝ :=
  ∑ x, max 0 (ν.weight x-μ.weight x)

theorem tv_bounded_loss (μ ν : Law X) (loss : X → ℝ)
    (hloss : ∀ x,loss x∈Set.Icc (0:ℝ) 1) :
    expect ν loss≤expect μ loss+tvPositive μ ν := by
  unfold expect tvPositive
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : ν.weight x≤μ.weight x
  · have hz : max 0 (ν.weight x-μ.weight x)=0 := max_eq_left (sub_nonpos.mpr h)
    rw [hz,add_zero]
    exact mul_le_mul_of_nonneg_right h (hloss x).1
  · have hn : 0≤ν.weight x-μ.weight x := by linarith
    rw [max_eq_right hn]
    nlinarith [mul_nonneg hn (sub_nonneg.mpr (hloss x).2)]

/-- Finite Markov inequality for the actual bad event. -/
theorem error_probability (μ : Law X) (f g : X → ℝ) (ε δ : ℝ)
    (hε : 0<ε) (h : expect μ (fun x=>(f x-g x)^2)≤ε^2*δ) :
    expect μ (fun x=>if ε<|f x-g x| then 1 else 0)≤δ := by
  classical
  have h1 : ε^2*expect μ (fun x=>if ε<|f x-g x| then 1 else 0) ≤
      expect μ (fun x=>(f x-g x)^2) := by
    rw [← expect_smul]
    apply expect_mono
    intro x
    by_cases hb : ε<|f x-g x|
    · simp only [if_pos hb,mul_one]
      nlinarith [sq_abs (f x-g x)]
    · simp [hb]
  exact le_of_mul_le_mul_left (h1.trans h) (by positivity : 0<ε^2)
end Laws

end
end Nightfall.BinaryCharacterV1
