import VolumeII.Service
import VolumeII.Evidence
/-! Squared-error degradation, symmetry of the invalid gaps and a mixed-strategy lower bound. -/
namespace VolumeII.Randomization
open Finset
variable {X Y Z U V : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem average (p : Z → ℝ) (pos : ∀ z, 0 ≤ p z) (a : ∑ z, p z = 1)
    (g : Z → ℝ) (x : ℝ) :
    (x - ∑ z, p z * g z)^2 ≤ ∑ z, p z * (x-g z)^2 := by
  let m := x - ∑ z, p z * g z
  have e : ∑ z, p z * (x - g z) = m := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,a,one_mul]
    rfl
  have q := Service.conditional_variance p (fun z => x-g z) m a e
  have z : 0 ≤ ∑ i, p i*((x-g i)-m)^2/2 :=
    sum_nonneg fun i _ => div_nonneg (mul_nonneg (pos i) (sq_nonneg _)) (by norm_num)
  simp only [div_eq_mul_inv,←sum_mul] at q z
  change m^2 ≤ _
  linarith

theorem garbling (p : X → Y → ℝ) (pos : ∀ x y, 0 ≤ p x y)
    (K : Y → Z → ℝ) (ok : ∀ y z, 0 ≤ K y z) (mass : ∀ y, ∑ z, K y z = 1)
    (target : X → ℝ) (g : Z → ℝ) :
    ∃ f : Y → ℝ, (∑ x, ∑ y, p x y * (target x - f y)^2) ≤
       ∑ x, ∑ z, (∑ y, p x y * K y z) * (target x - g z)^2 := by
  refine ⟨fun y => ∑ z, K y z * g z, sum_le_sum fun x _ => ?_⟩
  simp_rw [sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun z y => p x y * K y z * (target x-g z)^2)]
  apply sum_le_sum
  intro y _
  simp_rw [mul_assoc,←mul_sum]
  exact mul_le_mul_of_nonneg_left (average _ (ok y) (mass y) g _) (pos x y)

theorem mean_gap {m k : ℕ} (h : k ≤ m) [Fintype U] [Fintype V]
    (gap : U → V → ℕ) (count : Fintype.card V = m-k+1) (i : V)
    (p : U → ℝ) (mass : ∑ u, p u = 1) (total : ∀ u, ∑ j, gap u j = k)
    (swap : ∀ j, ∃ σ : U ≃ U, ∀ u, p (σ u) = p u ∧ gap (σ u) i = gap u j) :
    (∑ u, p u * gap u i) + 1 = (m+1 : ℝ)/(m-k+1) := by
  have same (j : V) : (∑ u, p u * (gap u j : ℝ)) = ∑ u, p u * gap u i := by
    obtain ⟨σ,g⟩ := swap j
    exact Fintype.sum_equiv σ _ _ (fun u => by rw [(g u).1,(g u).2])
  apply Evidence.gap_mean _ _ h
  have r : (∑ j, ∑ u, p u * (gap u j : ℝ)) = k := by
    rw [sum_comm]
    simp_rw [←mul_sum,←Nat.cast_sum,total,←sum_mul,mass,one_mul]
  simp_rw [same,sum_const,card_univ,count,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at r
  exact r

theorem minimax_lower [Fintype U] [Fintype V] [Nonempty V] (cost : U → V → ℝ)
    (p : U → ℝ) (mass : ∑ u, p u = 1) (v : ℝ)
    (equal : ∀ u, ∑ j, cost u j = Fintype.card V * v) :
    ∃ j, v ≤ ∑ u, p u * cost u j := by
  by_contra! h
  have a := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h j)
  rw [sum_comm] at a
  simp_rw [←mul_sum,equal,←sum_mul,mass,one_mul,sum_const,card_univ,nsmul_eq_mul] at a
  exact lt_irrefl _ a
end VolumeII.Randomization
