import VolumeII.Service
import Mathlib.Data.Fintype.Pi
/-! Exact finite channel and risk calculations. An unused sign can be represented
by an independent fair report with correlation zero. -/
noncomputable section
namespace VolumeII.Signals
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
def sign (b : Bool) : ℝ := if b then 1 else -1
def one (i : I) (S : Finset I) (x : Bool) : ℝ := if i ∈ S then sign x else 1
def chi (S : Finset I) (x : I → Bool) : ℝ := ∏ i, one i S (x i)
def fair (_ : I → Bool) : ℝ := ∏ _ : I, (1/2 : ℝ)
def cond (r : I → ℝ) (y x : I → Bool) :=
  ∏ i, (1 + r i * sign (y i) * sign (x i)) / 2
def attenuation (r : I → ℝ) (S : Finset I) := ∏ i, if i ∈ S then r i else 1

omit [DecidableEq I] in
theorem symmetry (r : I → ℝ) (y x : I → Bool) : cond r y x = cond r x y := by
  apply prod_congr rfl
  intro i _
  ring

theorem total (r : I → ℝ) (y : I → Bool) : ∑ x, cond r y x = 1 := by
  unfold cond
  rw [← Fintype.prod_sum (fun i b => (1+r i*sign (y i)*sign b)/2)]
  apply prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  simp [sign]
  ring

theorem posterior (r : I → ℝ) (S : Finset I) (y : I → Bool) :
    ∑ x, cond r y x * chi S x = attenuation r S * chi S y := by
  unfold cond chi attenuation
  simp_rw [←prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => ((1+r i*sign (y i)*sign b)/2)*one i S b)]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases e : i ∈ S <;> simp [one,e,sign] <;> ring

theorem orthogonality (S T : Finset I) :
    ∑ x, fair x * chi S x * chi T x = if S = T then 1 else 0 := by
  unfold fair chi
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (1/2:ℝ)*one i S b*one i T b)]
  split
  next h =>
    subst T
    apply prod_eq_one
    intro i _
    by_cases e : i ∈ S <;> simp [one,e,sign]; norm_num
  next h =>
    have m : ∃ j, ¬ (j ∈ S ↔ j ∈ T) := by
      by_contra! e
      exact h (Finset.ext e)
    obtain ⟨j,p⟩ := m
    apply prod_eq_zero (mem_univ j)
    by_cases a : j ∈ S
    · have b : j ∉ T := fun h => p (iff_of_true a h)
      simp [one,a,b,sign]
    · have b : j ∈ T := by by_contra n; exact p (iff_of_false a n)
      simp [one,a,b,sign]

def predict (r : I → ℝ) (f : (I → Bool) → ℝ) (y : I → Bool) := ∑ x, cond r y x * f x

theorem walsh (r : I → ℝ) (b : Finset I → ℝ) (y : I → Bool) :
    predict r (fun x => ∑ S, b S * chi S x) y =
      ∑ S, (b S * attenuation r S) * chi S y := by
  unfold predict
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [mul_assoc,←posterior,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem variance_drop (r : I → ℝ) (f : (I → Bool) → ℝ) (y : I → Bool) :
    (∑ x, cond r y x * ((f x)^2 - (f x-predict r f y)^2)) = (predict r f y)^2 := by
  let m := predict r f y
  calc
    _ = (∑ x, cond r y x * f x)*(2*m) - (∑ x, cond r y x)*m^2 := by
      rw [sum_mul,sum_mul,←sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by dsimp [m];ring
    _ = _ := by rw [total]; unfold m predict;ring

theorem gain (r : I → ℝ) (b : Finset I → ℝ) :
    let f := fun x => ∑ S, b S * chi S x
    (∑ y, fair y * ∑ x, cond r y x * ((f x)^2 - (f x-predict r f y)^2)) =
      ∑ S, (b S * attenuation r S)^2 := by
  dsimp only
  simp_rw [variance_drop,walsh]
  exact Service.orthogonal_gain fair chi _ orthogonality

theorem greedy : (1/10 : ℚ)^2 / (1:ℚ)^2 = 1/100 := by norm_num
end VolumeII.Signals
