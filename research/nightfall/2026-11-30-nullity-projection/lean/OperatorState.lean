import CovarianceTerminal

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
open Nightfall.AllOrder.Quantum
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Operator (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E→L[ℂ]E

/-- A state on the bounded-operator algebra. Restricting a complex state
to its real part gives this real-linear positive normalized functional.
Normal density-operator states are a special case; finite rank is not
required for the scalar argument. -/
structure OperatorState (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  value : Operator E →ₗ[ℝ] ℝ
  positive : ∀ A : Operator E,0≤A→0≤value A
  normalized : value 1=1

theorem OperatorState.monotone (ω : OperatorState E) {A B : Operator E} (h : A≤B) :
    ω.value A≤ω.value B := by
  have hp := ω.positive (B-A) (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at hp

def operatorPath (P : Option I→Operator E) (U : ℕ→Operator E) :
    (T : ℕ)→(Fin T→Option I)→Operator E
  | 0,_ => 1
  | T+1,b => U T * P (b 0) * operatorPath P U T (fun j=>b j.succ)

theorem operatorPath_apply (P : Option I→Operator E) (U : ℕ→Operator E)
    (T : ℕ) (b : Fin T→Option I) (ψ : E) :
    operatorPath P U T b ψ=path (fun i=>(P i).toLinearMap)
      (fun j=>(U j).toLinearMap) ψ T b := by
  induction T with
  | zero => simp [operatorPath,path]
  | succ T ih => simp [operatorPath,path,ContinuousLinearMap.mul_apply,ih]

def circuitOperator (P : Option I→Operator E) (U : ℕ→Operator E)
    (T : ℕ) (x : I→ℝ) : Operator E :=
  ∑ b : Fin T→Option I,(∏ j,oracleSigns x (b j)) • operatorPath P U T b

theorem circuitOperator_apply (P : Option I→Operator E) (U : ℕ→Operator E)
    (T : ℕ) (x : I→ℝ) (ψ : E) :
    circuitOperator P U T x ψ=finalState (fun i=>(P i).toLinearMap)
      (fun j=>(U j).toLinearMap) ψ T x := by
  rw [finalState,run_path_expansion]
  simp [circuitOperator,ContinuousLinearMap.sum_apply,operatorPath_apply,
    ContinuousLinearMap.smul_apply]

theorem oracle_norm_eq (P : Option I→Operator E)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (x : I→ℝ) (hx : SignCube x) (ψ : E) :
    ‖oracle (fun i=>(P i).toLinearMap) (oracleSigns x) ψ‖=‖ψ‖ := by
  have hu (i : Option I) : |oracleSigns x i|=1 := by
    cases i with
    | none => simp [oracleSigns]
    | some i => rcases hx i with h|h <;> simp [oracleSigns,h]
  have h1 := orthogonal_sum_energy (fun i=>P i ψ) (hP ψ)
  rw [hsum] at h1
  have h2 := orthogonal_sum_energy (fun i=>(oracleSigns x i:ℂ) • P i ψ) (by
    intro i j hij
    rw [inner_smul_left,inner_smul_right,hP ψ i j hij]
    simp)
  unfold oracle
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h2,h1]
  simp [norm_smul,Complex.norm_real,Real.norm_eq_abs,hu]

theorem circuit_norm_eq (P : Option I→Operator E) (U : ℕ→Operator E)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (T : ℕ) (x : I→ℝ) (hx : SignCube x) (ψ : E) :
    ‖circuitOperator P U T x ψ‖=‖ψ‖ := by
  rw [circuitOperator_apply,finalState]
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [run]
    change ‖U T (oracle (fun i=>(P i).toLinearMap) (oracleSigns x)
      (run (fun i=>(P i).toLinearMap) (fun j=>(U j).toLinearMap) ψ T
        (fun _=>oracleSigns x)))‖=‖ψ‖
    rw [hU,oracle_norm_eq P hP hsum x hx,ih]

theorem circuit_adjoint_self (P : Option I→Operator E) (U : ℕ→Operator E)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (T : ℕ) (x : I→ℝ) (hx : SignCube x) :
    star (circuitOperator P U T x)*circuitOperator P U T x=1 := by
  let C := circuitOperator P U T x
  have hn : ∀ y,‖C y‖=‖y‖ := circuit_norm_eq P U hP hsum hU T x hx
  have hi : ∀ y z,inner ℂ (C y) (C z)=inner ℂ y z := by
    let e : E→ₗᵢ[ℂ]E := { C.toLinearMap with norm_map' := hn }
    exact e.inner_map_map
  ext z
  change (star C*C) z=z
  have h (y : E) : inner ℂ y ((star C*C) z)=inner ℂ y z := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact hi y z
  let v := (star C*C) z-z
  have hz : inner ℂ v v=0 := by
    change inner ℂ v ((star C*C) z-z)=0
    rw [inner_sub_right,h v,sub_self]
  have hn0 := congrArg Complex.re hz
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_re,Complex.zero_re] at hn0
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))

theorem operator_polynomial (P : Option I→Operator E) (U : ℕ→Operator E) (T : ℕ) :
    ∃ p : Poly I (Operator E),Degree T p ∧
      ∀ x,SignCube x→evaluate p x=circuitOperator P U T x := by
  classical
  choose R hR he using fun b : Fin T→Option I=>path_support b (univ:Finset (Fin T))
  let p : Poly I (Operator E) := fun S=>∑ b : Fin T→Option I,
    if R b=S then operatorPath P U T b else 0
  refine ⟨p,?_,?_⟩
  · intro S hS
    apply Finset.sum_eq_zero
    intro b _
    have hb : (R b).card≤T := by simpa using hR b
    have hn : R b≠S := fun h=>by rw [h] at hb; omega
    simp [p,hn]
  · intro x hx
    unfold evaluate p circuitOperator
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (R b)]
    · simp [he b x hx,cubeMonomial]
    · intro S _ hS
      simp [Ne.symm hS]
    · simp

def mixedAcceptance (ω : OperatorState E) (P : Option I→Operator E)
    (U : ℕ→Operator E) (M : Operator E) (T : ℕ) (x : I→ℝ) : ℝ :=
  ω.value (star (circuitOperator P U T x)*M*circuitOperator P U T x)

theorem mixedAcceptance_range (ω : OperatorState E) (P : Option I→Operator E)
    (U : ℕ→Operator E) (M : Operator E) (T : ℕ)
    (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (x : I→ℝ) (hx : SignCube x) :
    mixedAcceptance ω P U M T x∈Set.Icc (0:ℝ) 1 := by
  let C := circuitOperator P U T x
  have hC := circuit_adjoint_self P U hP hsum hU T x hx
  have hp : 0≤star C*M*C := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    simpa [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_def] using
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hM).adjoint_conj C
  have hq : 0≤star C*(1-M)*C := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    simpa [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_def] using
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h1)).adjoint_conj C
  have hle : star C*M*C≤1 := by
    apply sub_nonneg.mp
    simpa [mul_sub,sub_mul,hC] using hq
  exact ⟨ω.positive _ hp,by simpa [mixedAcceptance,C,ω.normalized] using ω.monotone hle⟩

/-- Scalar polynomial for arbitrary positive normalized operator states:
expansion is finite even when the workspace or density rank is infinite. -/
theorem mixedAcceptance_poly (ω : OperatorState E) (P : Option I→Operator E)
    (U : ℕ→Operator E) (M : Operator E) (T : ℕ)
    (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖) :
    ∃ g : Poly I ℝ,Degree (2*T) g ∧
      ∀ x,SignCube x→evaluate g x=mixedAcceptance ω P U M T x ∧
        evaluate g x∈Set.Icc (0:ℝ) 1 := by
  classical
  obtain ⟨p,hp,he⟩ := operator_polynomial P U T
  let g : Poly I ℝ := fun R=>∑ S : Finset I,∑ W : Finset I,
    if supportXor S W=R then ω.value (star (p S)*M*p W) else 0
  refine ⟨g,?_,?_⟩
  · intro R hR
    unfold g
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro W _
    by_cases h : supportXor S W=R
    · have hc := supportXor_card S W
      rw [h] at hc
      by_cases hs : S.card≤T
      · have hw : T<W.card := by omega
        simp [h,hp W hw]
      · simp [h,hp S (Nat.lt_of_not_ge hs)]
    · simp [h]
  · intro x hx
    have hv : evaluate g x=mixedAcceptance ω P U M T x := by
      calc
        _ = ∑ S : Finset I,∑ W : Finset I,∑ R : Finset I,
          cubeMonomial R x*(if supportXor S W=R then ω.value (star (p S)*M*p W) else 0) := by
            simp only [evaluate,g,smul_eq_mul,cubeMonomial,Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro S _
            rw [Finset.sum_comm]
        _ = ∑ S : Finset I,∑ W : Finset I,
          (cubeMonomial S x*cubeMonomial W x)*ω.value (star (p S)*M*p W) := by
            apply Finset.sum_congr rfl
            intro S _
            apply Finset.sum_congr rfl
            intro W _
            rw [cubeMonomial_mul S W x hx]
            simp [mul_ite]
        _ = _ := by
          unfold mixedAcceptance
          rw [← he x hx]
          simp only [evaluate,cubeMonomial,star_sum,star_smul,star_trivial,
            Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
            smul_eq_mul]
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro W _
          ring
    refine ⟨hv,?_⟩
    rw [hv]
    exact mixedAcceptance_range ω P U M T hM h1 hP hsum hU x hx

theorem arbitrary_mixed_simulation (a : I→V) (ω : OperatorState E)
    (P : Option I→Operator E) (U : ℕ→Operator E) (M : Operator E) (T : ℕ)
    (hT : 0<T) (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) ⌈(K a (2*T):ℝ)*(D (2*T)*W (2*T))^2/(4*(ε^2*δ))⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>mixedAcceptance ω P U M T (source a s))
        (fun s=>clip01 (evaluate g (source a s))) ε≤δ := by
  obtain ⟨p,hp,he⟩ := mixedAcceptance_poly ω P U M T hM h1 hP hsum hU
  obtain ⟨J,g,hJ,hg,herr⟩ := bounded_scalar_acceptance_simulation a p (2*T) (by omega)
    hp (fun x hx=>(he x hx).2) ε δ hε hδ
  refine ⟨J,g,hJ,hg,?_⟩
  simpa only [(fun s : Secret V=>(he (source a s) (source_sign a s)).1)] using herr

theorem zero_query_mixed (ω : OperatorState E) (P : Option I→Operator E)
    (U : ℕ→Operator E) (M : Operator E) (x : I→ℝ) :
    mixedAcceptance ω P U M 0 x=ω.value M := by
  simp [mixedAcceptance,circuitOperator,operatorPath]

theorem zero_effect_mixed (ω : OperatorState E) (P : Option I→Operator E)
    (U : ℕ→Operator E) (T : ℕ) (x : I→ℝ) :
    mixedAcceptance ω P U 0 T x=0 := by simp [mixedAcceptance]

theorem complementAcceptance (ω : OperatorState E) (P : Option I→Operator E)
    (U : ℕ→Operator E) (M : Operator E) (T : ℕ)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (x : I→ℝ) (hx : SignCube x) :
    mixedAcceptance ω P U (1-M) T x=1-mixedAcceptance ω P U M T x := by
  simp only [mixedAcceptance,mul_sub,sub_mul,mul_one,map_sub,
    circuit_adjoint_self P U hP hsum hU T x hx,ω.normalized]

end
end Nightfall.BinaryCharacterV1
