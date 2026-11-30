import CubeModels
import Model
import Mathlib

/-! Tensor Character v3.1, Section 3. Coefficient-space implementation of the
nullity filter. The rank/cardinality identities and analytic norm bridge must
be discharged separately; the conditional endpoints below are not Theorem 1
of the manuscript. -/
namespace Nightfall.TC31
open Finset
open Nightfall.TensorCharacterV12.Wave6
noncomputable section
set_option maxHeartbeats 20000000

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [DecidableEq V]

def frequency (a : I → V) (S : Finset I) : V := ∑ i ∈ S, a i

def retained (a : I → V) (S : Finset I) : Finset (Finset I) :=
  S.powerset.filter (fun T => frequency a T = frequency a S)

theorem mem_retained (a : I → V) (S T : Finset I) :
    T ∈ retained a S ↔ T ⊆ S ∧ frequency a T = frequency a S := by
  simp [retained]

theorem self_retained (a : I → V) (S : Finset I) :
    S ∈ retained a S := by simp [retained]

def nullityCount (a : I → V) (S : Finset I) : ℕ := (retained a S).card

def triangularWeight (a : I → V) (S T : Finset I) : ℝ :=
  (if T ∈ retained a S then 1 else 0) -
  (if T = S then (nullityCount a S : ℝ) else 0)

def stepWeight (a : I → V) (j : ℕ) (S T : Finset I) : ℝ :=
  (if T = S then 1 else 0) +
  triangularWeight a S T / ((2 : ℝ)^j - 1)

theorem triangular_diagonal (a : I → V) (S : Finset I) :
    triangularWeight a S S = 1 - (nullityCount a S : ℝ) := by
  simp [triangularWeight,self_retained]

theorem triangular_off_diagonal (a : I → V) (S T : Finset I)
    (h : T ≠ S) :
    triangularWeight a S T = if T ∈ retained a S then 1 else 0 := by
  simp [triangularWeight,h]

theorem step_outside (a : I → V) (j : ℕ) (S T : Finset I)
    (h : T ∉ retained a S) : stepWeight a j S T = 0 := by
  have hn : T ≠ S := by
    intro he
    subst T
    exact h (self_retained a S)
  simp [stepWeight,triangularWeight,h,hn]

theorem denominator_pos (j : ℕ) (hj : 0 < j) : 0 < (2 : ℝ)^j - 1 := by
  have hp : (1 : ℝ) < (2 : ℝ)^j := one_lt_pow₀ (by norm_num) (by omega)
  linarith

theorem step_nonnegative (a : I → V) (j : ℕ) (hj : 0 < j)
    (S T : Finset I) (hc : nullityCount a S ≤ 2^j) :
    0 ≤ stepWeight a j S T := by
  have hd := denominator_pos j hj
  by_cases h : T = S
  · subst T
    have hh : (nullityCount a S : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast hc
    simp only [stepWeight,triangular_diagonal,if_true]
    have hnum : -((2 : ℝ)^j - 1) ≤ 1 - (nullityCount a S : ℝ) := by linarith
    have hdiv : (-1 : ℝ) ≤ (1 - (nullityCount a S : ℝ)) / ((2 : ℝ)^j - 1) := by
      apply (le_div_iff₀ hd).2
      linarith
    linarith
  · rw [stepWeight,triangular_off_diagonal a S T h,if_neg h,zero_add]
    split_ifs <;> positivity

theorem step_top_zero (a : I → V) (j : ℕ) (hj : 0 < j)
    (S : Finset I) (hc : nullityCount a S = 2^j) :
    stepWeight a j S S = 0 := by
  have hh : (nullityCount a S : ℝ) = (2 : ℝ)^j := by exact_mod_cast hc
  simp only [stepWeight,triangular_diagonal,if_true,hh]
  field_simp [ne_of_gt (denominator_pos j hj)] <;> ring

def matrixApply (w : Finset I → Finset I → ℝ) : Coeff I →ₗ[ℝ] Coeff I where
  toFun p T := ∑ S : Finset I, p S * w S T
  map_add' p q := by
    funext T
    simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' r p := by
    funext T
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring

def stage (a : I → V) (j : ℕ) : Coeff I →ₗ[ℝ] Coeff I :=
  matrixApply (stepWeight a j)

def filterProjection (a : I → V) : ℕ → Coeff I →ₗ[ℝ] Coeff I
  | 0 => LinearMap.id
  | j+1 => (filterProjection a j).comp (stage a (j+1))

def InLayer (u : Finset I → ℕ) (j : ℕ) (p : Coeff I) : Prop :=
  ∀ S, j < u S → p S = 0

theorem stage_degree (a : I → V) (j d : ℕ) (p : Coeff I)
    (hp : Degree p d) : Degree (stage a j p) d := by
  intro T hT
  change (∑ S : Finset I, p S * stepWeight a j S T) = 0
  apply Finset.sum_eq_zero
  intro S _
  by_cases h : T ∈ retained a S
  · have hs := Finset.card_le_card ((mem_retained a S T).mp h).1
    rw [hp S (by omega),zero_mul]
  · rw [step_outside a j S T h,mul_zero]

theorem stage_descends (a : I → V) (u : Finset I → ℕ)
    (hcount : ∀ S, nullityCount a S = 2^(u S))
    (hdrop : ∀ S T, T ∈ retained a S → T ≠ S → u T < u S)
    (j : ℕ) (p : Coeff I) (hp : InLayer u (j+1) p) :
    InLayer u j (stage a (j+1) p) := by
  intro T hT
  change (∑ S : Finset I, p S * stepWeight a (j+1) S T) = 0
  apply Finset.sum_eq_zero
  intro S _
  by_cases hs : j+1 < u S
  · rw [hp S hs,zero_mul]
  by_cases hmem : T ∈ retained a S
  · by_cases he : T = S
    · subst T
      have hu : u S = j+1 := by omega
      have hc : nullityCount a S = 2^(j+1) := by rw [hcount,hu]
      rw [step_top_zero a (j+1) (by omega) S hc,mul_zero]
    · have hh := hdrop S T hmem he
      omega
  · rw [step_outside a (j+1) S T hmem,mul_zero]

theorem projection_descends (a : I → V) (u : Finset I → ℕ)
    (hcount : ∀ S, nullityCount a S = 2^(u S))
    (hdrop : ∀ S T, T ∈ retained a S → T ≠ S → u T < u S)
    (d : ℕ) (p : Coeff I) (hp : InLayer u d p) :
    InLayer u 0 (filterProjection a d p) := by
  induction d generalizing p with
  | zero => simpa [filterProjection] using hp
  | succ d ih =>
    change InLayer u 0 (filterProjection a d (stage a (d+1) p))
    exact ih _ (stage_descends a u hcount hdrop d p hp)

theorem projection_degree (a : I → V) (j d : ℕ) (p : Coeff I)
    (hp : Degree p d) : Degree (filterProjection a j p) d := by
  induction j generalizing p with
  | zero => simpa [filterProjection] using hp
  | succ j ih =>
    change Degree (filterProjection a j (stage a (j+1) p)) d
    exact ih _ (stage_degree a (j+1) d p hp)

/-- The finite-dimensional norm iteration, independent of tensor depth.
The one-step Chebyshev estimate remains a separate obligation. -/
def normFactor (B : ℝ) (j : ℕ) : ℝ := 1 + B / ((2 : ℝ)^j - 1)
def normProduct (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => normProduct B j * normFactor B (j+1)

theorem projection_norm_iterate (a : I → V) (B : ℝ) (hB : 0 ≤ B)
    (d : ℕ) (hstep : ∀ j, 0 < j → ∀ (p : Coeff I) (M : ℝ),
      Degree p d → Bounded p M →
      Bounded (stage a j p) (normFactor B j * M))
    (j : ℕ) (p : Coeff I) (M : ℝ) (hp : Degree p d)
    (hm : Bounded p M) :
    Bounded (filterProjection a j p) (normProduct B j * M) := by
  induction j generalizing p M with
  | zero => simpa [filterProjection,normProduct] using hm
  | succ j ih =>
    change Bounded (filterProjection a j (stage a (j+1) p))
      (normProduct B j * normFactor B (j+1) * M)
    rw [mul_assoc]
    exact ih _ _ (stage_degree a (j+1) d p hp) (hstep (j+1) (by omega) p M hp hm)

theorem retained_primitive (a : I → V) (S : Finset I)
    (hp : Primitive a S) : retained a S = {S} := by
  classical
  ext T
  rw [mem_retained,Finset.mem_singleton]
  constructor
  · rintro ⟨hsub,hfreq⟩
    by_contra hn
    have hne : (S \ T).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      apply hn
      apply Finset.Subset.antisymm hsub
      intro i hi
      by_contra hit
      have hmem : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hi, hit⟩
      rw [he] at hmem
      exact Finset.notMem_empty i hmem
    have hsum := Finset.sum_sdiff (f := a) hsub
    have hz : (∑ i ∈ S \ T, a i) = 0 := by
      unfold frequency at hfreq
      rw [hfreq] at hsum
      exact add_right_cancel (hsum.trans (zero_add _).symm)
    exact hp (S \ T) Finset.sdiff_subset hne hz
  · intro he
    subst T
    exact ⟨Finset.Subset.refl S,rfl⟩

theorem step_row_sum (a : I → V) (j : ℕ) (S : Finset I) :
    (∑ T : Finset I, stepWeight a j S T) = 1 := by
  classical
  have hret : (∑ T : Finset I, (if T ∈ retained a S then (1:ℝ) else 0)) =
      (nullityCount a S : ℝ) := by
    rw [← Finset.sum_filter]
    simp [nullityCount]
  have hd : (∑ T : Finset I, (if T = S then (nullityCount a S : ℝ) else 0)) =
      (nullityCount a S : ℝ) := by
    simp
  have hh : (∑ T : Finset I, triangularWeight a S T) = 0 := by
    unfold triangularWeight
    rw [Finset.sum_sub_distrib,hret,hd,sub_self]
  unfold stepWeight
  rw [Finset.sum_add_distrib,← Finset.sum_div,hh,zero_div,add_zero]
  simp

theorem stage_code (a : I → V) (j : ℕ) (p : Coeff I) (chi : V → ℝ) :
    codeEval a chi (stage a j p) = codeEval a chi p := by
  classical
  change (∑ T : Finset I, (∑ S : Finset I, p S * stepWeight a j S T) *
    chi (frequency a T)) = ∑ S : Finset I, p S * chi (frequency a S)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  calc
    _ = ∑ T : Finset I, p S * stepWeight a j S T * chi (frequency a S) := by
      apply Finset.sum_congr rfl
      intro T _
      by_cases hm : T ∈ retained a S
      · rw [((mem_retained a S T).mp hm).2]
      · simp [step_outside a j S T hm]
    _ = p S * (∑ T : Finset I, stepWeight a j S T) * chi (frequency a S) := by
      rw [Finset.mul_sum,Finset.sum_mul]
    _ = _ := by rw [step_row_sum,mul_one]

theorem projection_code (a : I → V) (d : ℕ) (p : Coeff I) (chi : V → ℝ) :
    codeEval a chi (filterProjection a d p) = codeEval a chi p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    change codeEval a chi (filterProjection a d (stage a (d+1) p)) = _
    rw [ih,stage_code]

theorem primitive_stage_weight (a : I → V) (j : ℕ) (S T : Finset I)
    (hp : Primitive a S) :
    stepWeight a j S T = if T = S then 1 else 0 := by
  have hr := retained_primitive a S hp
  by_cases ht : T = S
  · subst T
    simp [stepWeight,triangularWeight,nullityCount,hr]
  · have hn : T ∉ retained a S := by simp [hr,ht]
    rw [step_outside a j S T hn,if_neg ht]

theorem stage_fixed (a : I → V) (j : ℕ) (p : Coeff I)
    (hp : PrimitiveCoeffs a p) : stage a j p = p := by
  classical
  funext T
  change (∑ S : Finset I, p S * stepWeight a j S T) = p T
  rw [Finset.sum_eq_single T]
  · by_cases ht : Primitive a T
    · rw [primitive_stage_weight a j T T ht,if_pos rfl,mul_one]
    · rw [hp T ht,zero_mul]
  · intro S _ hs
    by_cases hpS : Primitive a S
    · rw [primitive_stage_weight a j S T hpS,if_neg (Ne.symm hs),mul_zero]
    · rw [hp S hpS,zero_mul]
  · simp

theorem projection_fixed (a : I → V) (d : ℕ) (p : Coeff I)
    (hp : PrimitiveCoeffs a p) : filterProjection a d p = p := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change filterProjection a d (stage a (d+1) p) = p
    rw [stage_fixed a (d+1) p hp,ih]

theorem projection_primitive (a : I → V) (u : Finset I → ℕ)
    (hcount : ∀ S, nullityCount a S = 2^(u S))
    (hdrop : ∀ S T, T ∈ retained a S → T ≠ S → u T < u S)
    (hzero : ∀ S, u S = 0 → Primitive a S)
    (d : ℕ) (p : Coeff I) (hp : InLayer u d p) :
    PrimitiveCoeffs a (filterProjection a d p) := by
  have hh := projection_descends a u hcount hdrop d p hp
  intro S hn
  apply hh S
  by_contra! hz
  exact hn (hzero S (by omega))

theorem projection_idempotent (a : I → V) (u : Finset I → ℕ)
    (hcount : ∀ S, nullityCount a S = 2^(u S))
    (hdrop : ∀ S T, T ∈ retained a S → T ≠ S → u T < u S)
    (hzero : ∀ S, u S = 0 → Primitive a S)
    (d : ℕ) (p : Coeff I) (hp : InLayer u d p) :
    filterProjection a d (filterProjection a d p) = filterProjection a d p :=
  projection_fixed a d _ (projection_primitive a u hcount hdrop hzero d p hp)

end
end Nightfall.TC31
#print axioms Nightfall.TC31.stage_descends
#print axioms Nightfall.TC31.projection_descends
#print axioms Nightfall.TC31.projection_degree
#print axioms Nightfall.TC31.projection_norm_iterate

#print axioms Nightfall.TC31.stage_code
#print axioms Nightfall.TC31.projection_code
#print axioms Nightfall.TC31.projection_idempotent
