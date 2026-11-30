import HilbertObservation
import QuantumDegree
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
open Nightfall.AllOrder.Quantum
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def bits (x : I→ℝ) : I→Bool := fun i=>decide (x i=1)

theorem bits_sign (x : I→ℝ) (hx : SignCube x) :
    toSigns (bits x)=x := by
  funext i
  rcases hx i with h|h <;> simp [bits,toSigns,h]

def sourceBad (a : I→V) (f g : Secret V→ℝ) (ε : ℝ) : ℝ :=
  ((univ.filter (fun s=>ε<|f s-g s|)).card:ℝ) /
    (Fintype.card (Secret V):ℝ)

def secretLaw (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
    Law (Secret V) where
  weight _ := (Fintype.card (Secret V):ℝ)⁻¹
  nonneg _ := by positivity
  mass := by
    have h : (Fintype.card (Secret V):ℝ)≠0 := by positivity
    simp [nsmul_eq_mul,h]

theorem secret_expect (f : Secret V→ℝ) :
    expect (secretLaw V) f=average f := by
  simp [expect,secretLaw,average,← Finset.mul_sum,div_eq_mul_inv,mul_comm]

theorem secret_markov (a : I→V) (f g : Secret V→ℝ) (ε δ : ℝ)
    (hε : 0<ε) (h : average (fun s=>(f s-g s)^2)≤ε^2*δ) :
    sourceBad a f g ε≤δ := by
  have hh := error_probability (secretLaw V) f g ε δ hε (by rwa [secret_expect])
  rw [secret_expect] at hh
  unfold sourceBad average at *
  simpa [← Finset.sum_filter] using hh

theorem bounded_scalar_acceptance_simulation (a : I→V) (p : Poly I ℝ) (d : ℕ)
    (hd : 0<d) (hp : Degree d p)
    (hb : ∀ x,SignCube x→evaluate p x∈Set.Icc (0:ℝ) 1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) ⌈(K a d:ℝ)*(D d*W d)^2/(4*(ε^2*δ))⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>evaluate p (source a s)) (fun s=>clip01 (evaluate g (source a s))) ε≤δ := by
  have hB : Bounded p 1 := by
    intro x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  obtain ⟨J,g,hJ,hsupp,hgd,hrisk⟩ := scalar_at_risk a p d 1 (ε^2*δ) hd
    (by norm_num) (by positivity) hp hB
  refine ⟨J,g,by simpa using hJ,hsupp,?_⟩
  apply secret_markov a _ _ ε δ hε
  have h := expect_clipped_risk (secretLaw V)
    (fun s=>evaluate p (source a s)) (fun s=>evaluate g (source a s))
    (fun s=>hb _ (source_sign a s))
  rw [secret_expect,secret_expect] at h
  exact h.trans (by simpa [sourceRisk,average,Real.norm_eq_abs,sq_abs] using hrisk)

section Physical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def oracleSigns (x : I→ℝ) : Option I→ℝ
  | none => 1
  | some i => x i

def finalState (P : Option I→E→ₗ[ℂ]E) (U : ℕ→E→ₗ[ℂ]E)
    (ψ : E) (T : ℕ) (x : I→ℝ) : E :=
  run P U ψ T (fun _=>oracleSigns x)

def acceptance (P : Option I→E→ₗ[ℂ]E) (U : ℕ→E→ₗ[ℂ]E)
    (ψ : E) (effect : E→ₗ[ℂ]E) (T : ℕ) (x : I→ℝ) : ℝ :=
  (inner ℂ (finalState P U ψ T x) (effect (finalState P U ψ T x))).re

/-- Recover the existing Born expansion under the exact new cube model. -/
theorem physical_acceptance_poly (P : Option I→E→ₗ[ℂ]E) (U : ℕ→E→ₗ[ℂ]E)
    (ψ : E) (effect : E→ₗ[ℂ]E) (T : ℕ)
    (hP : ∀ x a b,a≠b→inner ℂ (P a x) (P b x)=0)
    (hsum : ∀ x,∑ a,P a x=x) (hU : ∀ k x,‖U k x‖≤‖x‖)
    (hψ : ‖ψ‖≤1) (hE : ∀ x,‖effect x‖≤‖x‖)
    (hpos : ∀ x,0≤(inner ℂ x (effect x)).re) :
    ∃ p : Poly I ℝ, Degree (2*T) p ∧
      ∀ x,SignCube x→evaluate p x=acceptance P U ψ effect T x ∧
        evaluate p x∈Set.Icc (0:ℝ) 1 := by
  obtain ⟨g,hd,hev,hb⟩ := Nightfall.TensorCharacterV21.quantum_acceptance_degree
    P U ψ effect T hP hsum hU hψ hE hpos
  refine ⟨g,by simpa [Degree,Nightfall.TensorCharacterV12.Wave6.Degree,two_mul] using hd,?_⟩
  intro x hx
  have hs := bits_sign x hx
  have hsign : Nightfall.TensorCharacterV21.querySign (bits x)=oracleSigns x := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      have h := congrFun hs i
      exact h
  have he : Nightfall.TensorCharacterV12.Wave6.ambientEval (bits x) g=evaluate g x := by
    unfold Nightfall.TensorCharacterV12.Wave6.ambientEval evaluate
    simp only [smul_eq_mul]
    apply Finset.sum_congr rfl
    intro S _
    have hh : (∏ i∈S,Nightfall.TensorCharacterV12.Wave6.sign (bits x i))=∏ i∈S,x i := by
      apply Finset.prod_congr rfl
      intro i _
      exact congrFun hs i
    rw [hh]
    ring
  rw [← he]
  constructor
  · simpa [acceptance,finalState,hsign] using hev (bits x)
  · exact hb (bits x)

/-- Scalar terminal, with the actual coherent path functional. -/
theorem physical_scalar_simulation (a : I→V)
    (P : Option I→E→ₗ[ℂ]E) (U : ℕ→E→ₗ[ℂ]E) (ψ : E)
    (effect : E→ₗ[ℂ]E) (T : ℕ) (hT : 0<T)
    (hP : ∀ x a b,a≠b→inner ℂ (P a x) (P b x)=0)
    (hsum : ∀ x,∑ a,P a x=x) (hU : ∀ k x,‖U k x‖≤‖x‖)
    (hψ : ‖ψ‖≤1) (hE : ∀ x,‖effect x‖≤‖x‖)
    (hpos : ∀ x,0≤(inner ℂ x (effect x)).re)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) ⌈(K a (2*T):ℝ)*(D (2*T)*W (2*T))^2/(4*(ε^2*δ))⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>acceptance P U ψ effect T (source a s))
        (fun s=>clip01 (evaluate g (source a s))) ε≤δ := by
  obtain ⟨p,hp,he⟩ := physical_acceptance_poly P U ψ effect T hP hsum hU hψ hE hpos
  obtain ⟨J,g,hJ,hg,herr⟩ := bounded_scalar_acceptance_simulation a p (2*T) (by omega) hp
    (fun x hx=>(he x hx).2) ε δ hε hδ
  refine ⟨J,g,hJ,hg,?_⟩
  simpa only [(fun s : Secret V=>(he (source a s) (source_sign a s)).1)] using herr

/-- Finite mixed-state acceptance is the actual convex ensemble of
the physical acceptance polynomials. -/
theorem physical_ensemble_poly {A : Type*} [Fintype A]
    (P : Option I→E→ₗ[ℂ]E) (U : ℕ→E→ₗ[ℂ]E) (ψ : A→E)
    (w : A→ℝ) (effect : E→ₗ[ℂ]E) (T : ℕ)
    (hP : ∀ x a b,a≠b→inner ℂ (P a x) (P b x)=0)
    (hsum : ∀ x,∑ a,P a x=x) (hU : ∀ k x,‖U k x‖≤‖x‖)
    (hψ : ∀ j,‖ψ j‖≤1) (hE : ∀ x,‖effect x‖≤‖x‖)
    (hpos : ∀ x,0≤(inner ℂ x (effect x)).re)
    (hw : ∀ j,0≤w j) (hm : ∑ j,w j=1) :
    ∃ p : Poly I ℝ,Degree (2*T) p ∧
      ∀ x,SignCube x→
        evaluate p x=∑ j,w j*acceptance P U (ψ j) effect T x ∧
        evaluate p x∈Set.Icc (0:ℝ) 1 := by
  classical
  choose p hd he using fun j=>physical_acceptance_poly P U (ψ j) effect T hP hsum hU (hψ j) hE hpos
  let g : Poly I ℝ := fun S=>∑ j,w j*p j S
  refine ⟨g,?_,?_⟩
  · intro S hS
    simp [g,fun j=>hd j S hS]
  · intro x hx
    have hv : evaluate g x=∑ j,w j*evaluate (p j) x := by
      unfold evaluate g
      simp only [smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring
    rw [hv]
    refine ⟨?_,?_⟩
    · apply Finset.sum_congr rfl
      intro j _
      rw [(he j x hx).1]
    · refine ⟨Finset.sum_nonneg (fun j _=>mul_nonneg (hw j) (he j x hx).2.1),?_⟩
      calc
        _ ≤ ∑ j,w j*1 := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (he j x hx).2.2 (hw j))
        _ = 1 := by simpa using hm

/-- The positive-effect square root is not postulated: obtain it from
the pinned Mathlib continuous functional calculus on a complete Hilbert
space. This gives both its Born identity and the norm bound. -/
theorem effect_square_root [CompleteSpace E] (M : E→L[ℂ]E) (hM : 0≤M) (h1 : M≤1) :
    ∃ A : E→L[ℂ]E,
      (∀ x,‖A x‖^2=(inner ℂ x (M x)).re) ∧ (∀ x,‖A x‖≤‖x‖) ∧
      LinearMap.ker A.toLinearMap=LinearMap.ker M.toLinearMap := by
  let A := CFC.sqrt M
  have hs : IsSelfAdjoint A := (CFC.sqrt_nonneg M).isSelfAdjoint
  have hsq : A*A=M := CFC.sqrt_mul_sqrt_self M hM
  have he (x : E) : ‖A x‖^2=(inner ℂ x (M x)).re := by
    have h : inner ℂ (A x) (A x)=inner ℂ x (M x) := by
      rw [← ContinuousLinearMap.adjoint_inner_left,IsSelfAdjoint.adjoint_eq hs,
        ← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,hsq]
    have hh := congrArg Complex.re h
    simpa [inner_self_eq_norm_sq_to_K] using hh
  refine ⟨A,he,?_,?_⟩
  · intro x
    have hp := (ContinuousLinearMap.le_def.mp h1).re_inner_nonneg_left x
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply_eq_self,inner_sub_left,
      Complex.sub_re,inner_self_eq_norm_sq_to_K,Complex.ofReal_re] at hp
    have hc := congrArg Complex.re (inner_conj_symm (M x) x)
    simp at hc
    have h := he x
    nlinarith [norm_nonneg (A x),norm_nonneg x]
  · ext x
    simp only [LinearMap.mem_ker,ContinuousLinearMap.coe_coe]
    constructor
    · intro h
      rw [← hsq,ContinuousLinearMap.mul_apply,h,map_zero]
    · intro h
      have hh := he x
      rw [h,inner_zero_right,Complex.zero_re] at hh
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A x)])

end Physical
end
end Nightfall.BinaryCharacterV1
