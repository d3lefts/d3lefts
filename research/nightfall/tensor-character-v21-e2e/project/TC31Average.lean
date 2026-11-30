import TC31Kernel
import TC31Chebyshev

namespace Nightfall.TC31
open Finset
open Nightfall.TensorCharacterV21 (Binary binaryChar pair cubeSign secretSigns
  actual_walsh_model character_sum)
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign)
noncomputable section
set_option maxHeartbeats 30000000
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

def secretAverage (f : (P → Binary) → ℝ) : ℝ :=
  (∑ s, f s) / (Fintype.card (P → Binary) : ℝ)

theorem average_character (a : I → P → Binary) (U : Finset I) :
    secretAverage (fun s => ∏ i ∈ U, cubeSign (secretSigns a s i)) =
      if frequency a U = 0 then 1 else 0 := by
  unfold secretAverage
  simp_rw [actual_walsh_model]
  change (∑ s : P → Binary,binaryChar (pair s (frequency a U))) /
    (Fintype.card (P → Binary):ℝ) = _
  rw [character_sum]
  have hN : (Fintype.card (P → Binary):ℝ) ≠ 0 := by positivity
  split_ifs <;> simp [hN]

theorem average_add_monomial (a : I → P → Binary) (S : Finset I)
    (w : I → ℝ) :
    secretAverage (fun s => ∏ i ∈ S, (w i+cubeSign (secretSigns a s i))) =
      ∑ T ∈ retained a S, ∏ i ∈ T,w i := by
  classical
  unfold secretAverage
  simp_rw [Finset.prod_add]
  rw [Finset.sum_comm,Finset.sum_div]
  calc
    _ = ∑ T ∈ S.powerset, (∏ i ∈ T,w i) *
        secretAverage (fun s => ∏ i ∈ S \ T,cubeSign (secretSigns a s i)) := by
      apply Finset.sum_congr rfl
      intro T _
      unfold secretAverage
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      simp_rw [average_character]
      unfold retained
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T hT
      have hsub := Finset.mem_powerset.mp hT
      have hsum := sum_complement a S T hsub
      have hz : frequency a (S \ T)=0 ↔ frequency a T=frequency a S := by
        constructor
        · intro h
          simpa [h] using hsum
        · intro h
          rw [h] at hsum
          exact add_right_cancel (hsum.trans (zero_add _).symm)
      by_cases h : frequency a T = frequency a S <;> simp [h,hz]

theorem average_mult_monomial (a : I → P → Binary) (S : Finset I)
    (w : I → ℝ) :
    secretAverage (fun s => ∏ i ∈ S, w i*(1+cubeSign (secretSigns a s i))) =
      (nullityCount a S : ℝ)*(∏ i ∈ S,w i) := by
  simp_rw [Finset.prod_mul_distrib]
  unfold secretAverage
  rw [← Finset.mul_sum]
  have h := average_add_monomial a S (fun _ => (1:ℝ))
  simp only [Finset.prod_const_one,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  change (∑ s : P → Binary, ∏ i ∈ S, 1+cubeSign (secretSigns a s i)) /
    (Fintype.card (P → Binary):ℝ) = (nullityCount a S:ℝ) at h
  rw [mul_div_assoc,h,mul_comm]

def avgA (a : I → P → Binary) (p : Coeff I) (w : I → ℝ) : ℝ :=
  secretAverage (fun s => realEval p (fun i => w i+cubeSign (secretSigns a s i)))
def avgD (a : I → P → Binary) (p : Coeff I) (w : I → ℝ) : ℝ :=
  secretAverage (fun s => realEval p (fun i => w i*(1+cubeSign (secretSigns a s i))))

theorem avgA_coeff (a : I → P → Binary) (p : Coeff I) (w : I → ℝ) :
    avgA a p w = ∑ S : Finset I,p S*(∑ T ∈ retained a S,∏ i ∈ T,w i) := by
  unfold avgA secretAverage realEval
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.mul_sum,mul_div_assoc]
  exact congrArg (p S * ·) (average_add_monomial a S w)

theorem avgD_coeff (a : I → P → Binary) (p : Coeff I) (w : I → ℝ) :
    avgD a p w = ∑ S : Finset I,p S*((nullityCount a S : ℝ)*∏ i ∈ S,w i) := by
  unfold avgD secretAverage realEval
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.mul_sum,mul_div_assoc]
  exact congrArg (p S * ·) (average_mult_monomial a S w)

theorem row_weight_eval (a : I → P → Binary) (j : ℕ) (S : Finset I)
    (w : I → ℝ) :
    (∑ T : Finset I, stepWeight a j S T * ∏ i ∈ T,w i) =
      (∏ i ∈ S,w i) +
      ((∑ T ∈ retained a S,∏ i ∈ T,w i) -
        (nullityCount a S:ℝ)*(∏ i ∈ S,w i))/((2:ℝ)^j-1) := by
  classical
  let m : Finset I → ℝ := fun T => ∏ i ∈ T,w i
  change (∑ T : Finset I,stepWeight a j S T*m T) = _
  have hrow (T : Finset I) : stepWeight a j S T*m T =
      (if T=S then m T else 0) +
      ((if T ∈ retained a S then m T else 0) -
        (if T=S then (nullityCount a S:ℝ)*m T else 0))/((2:ℝ)^j-1) := by
    unfold stepWeight triangularWeight
    split_ifs <;> ring
  simp_rw [hrow]
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib]
  have hret : (∑ T : Finset I,if T ∈ retained a S then m T else 0) =
      ∑ T ∈ retained a S,m T := by rw [← Finset.sum_filter]; simp
  rw [hret]
  simp [m]

theorem stage_eval_average (a : I → P → Binary) (j : ℕ) (p : Coeff I)
    (x : I → Bool) :
    ambientEval x (stage a j p) =
      ambientEval x p +
      (avgA a p (fun i => sign (x i))-avgD a p (fun i => sign (x i)))/
        ((2:ℝ)^j-1) := by
  let w : I → ℝ := fun i => sign (x i)
  rw [← realEval_cube,← realEval_cube,avgA_coeff,avgD_coeff]
  change (∑ T : Finset I,(∑ S : Finset I,p S*stepWeight a j S T)*
    (∏ i ∈ T,w i)) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (S : Finset I) :
      (∑ T : Finset I,p S*stepWeight a j S T*(∏ i ∈ T,w i)) =
        p S*(∑ T : Finset I,stepWeight a j S T*(∏ i ∈ T,w i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    ring
  simp_rw [h,row_weight_eval]
  unfold realEval
  simp_rw [mul_add,Finset.sum_add_distrib,← mul_div_assoc,mul_sub,Finset.sum_div,
    Finset.sum_sub_distrib]

theorem abs_secretAverage_le (f : (P → Binary) → ℝ) (B : ℝ)
    (h : ∀ s,|f s|≤B) : |secretAverage f|≤B := by
  unfold secretAverage
  rw [abs_div,abs_of_pos (by positivity : 0 < (Fintype.card (P → Binary):ℝ))]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∑ s : P → Binary,|f s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : P → Binary,B := Finset.sum_le_sum fun s _ => h s
    _ = _ := by simp [mul_comm]

theorem scaled_offcube_bound (p : Coeff I) (d : ℕ) (hd : Degree p d)
    (M : ℝ) (hM : 0<M) (hp : Bounded p M) (w : I → ℝ)
    (hw : ∀ i, |w i|≤2) :
    |realEval p w|≤chebAtTwo d*M := by
  let q : Coeff I := fun S => p S/M
  have hq : Degree q d := fun S hs => by simp [q,hd S hs]
  have hscale (u : I → ℝ) : realEval q u = realEval p u/M := by
    unfold q realEval
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    ring
  have hb : Bounded q 1 := by
    intro x
    rw [← realEval_cube,hscale,realEval_cube,abs_div,abs_of_pos hM]
    exact (div_le_iff₀ hM).2 (by simpa using hp x)
  have h := unit_offcube_bound q d hq hb w hw
  rw [hscale,abs_div,abs_of_pos hM] at h
  exact (div_le_iff₀ hM).mp h

theorem concrete_stage_norm (a : I → P → Binary) (j d : ℕ)
    (hj : 0<j) (p : Coeff I) (M : ℝ) (hM : 0<M)
    (hd : Degree p d) (hp : Bounded p M) :
    Bounded (stage a j p) (normFactor (2*chebAtTwo d) j*M) := by
  intro x
  let w : I → ℝ := fun i => sign (x i)
  have hx (i : I) : |w i|=1 := by
    unfold w
    cases x i <;> simp [sign]
  have hy (s : P → Binary) (i : I) : |cubeSign (secretSigns a s i)|=1 := by
    cases secretSigns a s i <;> simp [cubeSign]
  have hA : |avgA a p w| ≤ chebAtTwo d*M := by
    apply abs_secretAverage_le
    intro s
    apply scaled_offcube_bound p d hd M hM hp
    intro i
    exact (abs_add_le _ _).trans (by rw [hx,hy]; norm_num)
  have hD : |avgD a p w| ≤ chebAtTwo d*M := by
    apply abs_secretAverage_le
    intro s
    apply scaled_offcube_bound p d hd M hM hp
    intro i
    rw [abs_mul,hx,one_mul]
    exact (abs_add_le _ _).trans (by rw [abs_one,hy]; norm_num)
  have hden := denominator_pos j hj
  rw [stage_eval_average]
  change |ambientEval x p+(avgA a p w-avgD a p w)/((2:ℝ)^j-1)| ≤ _
  calc
    _ ≤ |ambientEval x p|+|(avgA a p w-avgD a p w)/((2:ℝ)^j-1)| := abs_add_le _ _
    _ ≤ M+(2*chebAtTwo d*M)/((2:ℝ)^j-1) := by
      rw [abs_div,abs_of_pos hden]
      apply add_le_add (hp x)
      apply (div_le_div_iff_of_pos_right hden).2
      have h := abs_sub_le (avgA a p w) 0 (avgD a p w)
      rw [sub_zero,zero_sub,abs_neg] at h
      linarith
    _ = _ := by unfold normFactor; ring

theorem concrete_projection_norm (a : I → P → Binary) (d j : ℕ)
    (p : Coeff I) (M : ℝ) (hM : 0<M) (hd : Degree p d) (hp : Bounded p M) :
    Bounded (filterProjection a j p) (normProduct (2*chebAtTwo d) j*M) := by
  have hC : 0≤2*chebAtTwo d := by
    have h := chebAtTwo_nonneg (I := I) d
    linarith
  induction j generalizing p M with
  | zero => simpa [filterProjection,normProduct] using hp
  | succ j ih =>
    have hj : 0<j+1 := by omega
    have hf : 0 < normFactor (2*chebAtTwo d) (j+1) := by
      unfold normFactor
      have h := div_nonneg hC (denominator_pos _ hj).le
      linarith
    change Bounded (filterProjection a j (stage a (j+1) p))
      (normProduct (2*chebAtTwo d) j*normFactor (2*chebAtTwo d) (j+1)*M)
    rw [mul_assoc]
    exact ih _ _ (mul_pos hf hM) (stage_degree a (j+1) d p hd)
      (concrete_stage_norm a (j+1) d hj p M hM hd hp)

end
end Nightfall.TC31
#print axioms Nightfall.TC31.average_add_monomial
#print axioms Nightfall.TC31.average_mult_monomial
#print axioms Nightfall.TC31.stage_eval_average
#print axioms Nightfall.TC31.concrete_projection_norm
