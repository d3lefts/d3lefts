import OperatorState

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The finite-rank square root identity does not need a contraction
hypothesis; this is used for density operators before their trace is set. -/
theorem positive_sqrt (ρ : Operator E) (hρ : 0≤ρ) :
    ∃ B : Operator E, IsSelfAdjoint B ∧ B*B=ρ ∧
      LinearMap.ker B.toLinearMap=LinearMap.ker ρ.toLinearMap := by
  let B := CFC.sqrt ρ
  have hs : IsSelfAdjoint B := (CFC.sqrt_nonneg ρ).isSelfAdjoint
  have hsq : B*B=ρ := CFC.sqrt_mul_sqrt_self ρ hρ
  refine ⟨B,hs,hsq,?_⟩
  ext x
  simp only [LinearMap.mem_ker,ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    rw [← hsq,ContinuousLinearMap.mul_apply,h,map_zero]
  · intro h
    have he : inner ℂ (B x) (B x)=inner ℂ x (ρ x) := by
      rw [← ContinuousLinearMap.adjoint_inner_right,IsSelfAdjoint.adjoint_eq hs,
        ← ContinuousLinearMap.mul_apply,hsq]
    rw [h,inner_zero_right,inner_self_eq_norm_sq_to_K] at he
    have hh := congrArg Complex.re he
    simp at hh
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (B x)])

theorem density_range_eq (B ρ : Operator E) (k : ℕ) (hB : B*B=ρ)
    (hker : LinearMap.ker B.toLinearMap=LinearMap.ker ρ.toLinearMap)
    (hk : 0<k) (hr : Module.finrank ℂ (LinearMap.range ρ.toLinearMap)=k) :
    LinearMap.range B.toLinearMap=LinearMap.range ρ.toLinearMap := by
  have hb : Module.finrank ℂ (LinearMap.range B.toLinearMap)=k :=
    (effect_sqrt_rank B ρ hker).trans hr
  haveI : FiniteDimensional ℂ (LinearMap.range B.toLinearMap) :=
    Module.finite_of_finrank_pos (by rw [hb]; exact hk)
  have hle : LinearMap.range ρ.toLinearMap≤LinearMap.range B.toLinearMap := by
    rintro y ⟨x,rfl⟩
    exact ⟨B x,by simp [← hB,ContinuousLinearMap.mul_apply]⟩
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hb,hr])).symm

/-- A positive rank-k operator is a sum of k actual rank-one operators.
Use the square-root image basis, so the ambient workspace can be infinite. -/
theorem density_factorization (ρ : Operator E) (k : ℕ) (hρ : 0≤ρ)
    (hk : 0<k) (hr : Module.finrank ℂ (LinearMap.range ρ.toLinearMap)=k) :
    ∃ (b : OrthonormalBasis (Fin k) ℂ (LinearMap.range ρ.toLinearMap))
      (v : Fin k→E),
      ρ=∑ j,InnerProductSpace.rankOne ℂ (v j) (v j) ∧
      (∀ j,v j∈LinearMap.range ρ.toLinearMap) ∧
      (∀ j,‖v j‖^2=(inner ℂ (b j : E) (ρ (b j : E))).re) := by
  obtain ⟨B,hs,hB,hker⟩ := positive_sqrt ρ hρ
  have he := density_range_eq B ρ k hB hker hk hr
  let F := LinearMap.range ρ.toLinearMap
  letI : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by change 0<Module.finrank ℂ (LinearMap.range ρ.toLinearMap); omega)
  let b : OrthonormalBasis (Fin k) ℂ F :=
    (stdOrthonormalBasis ℂ F).reindex (finCongr hr)
  let v : Fin k→E := fun j=>B (b j : E)
  refine ⟨b,v,?_,?_,?_⟩
  · ext x
    have hx : B x∈F := by rw [show F=LinearMap.range ρ.toLinearMap from rfl,←he]; exact ⟨x,rfl⟩
    let z : F := ⟨B x,hx⟩
    have hrepr := congrArg Subtype.val (b.sum_repr z)
    change (∑ j,b.repr z j • (b j : E))=B x at hrepr
    have hh := congrArg B hrepr
    simp only [map_sum,map_smul] at hh
    rw [← hB,ContinuousLinearMap.mul_apply,←hh,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [InnerProductSpace.rankOne_apply,b.repr_apply_apply]
    change inner ℂ (b j : E) (B x) • B (b j : E)=inner ℂ (B (b j : E)) x • B (b j : E)
    rw [← ContinuousLinearMap.adjoint_inner_left,IsSelfAdjoint.adjoint_eq hs]
  · intro j
    rw [← he]
    exact ⟨(b j : E),rfl⟩
  · intro j
    have h : inner ℂ (v j) (v j)=inner ℂ (b j : E) (ρ (b j : E)) := by
      dsimp [v]
      rw [← ContinuousLinearMap.adjoint_inner_right,IsSelfAdjoint.adjoint_eq hs,
        ← ContinuousLinearMap.mul_apply,hB]
    simpa [inner_self_eq_norm_sq_to_K] using congrArg Complex.re h

/-- Trace of a positive finite-rank density, computed in an orthonormal
basis of its actual image. This avoids introducing a finite ambient rank. -/
def densityTrace {k : ℕ} (ρ : Operator E)
    (b : OrthonormalBasis (Fin k) ℂ (LinearMap.range ρ.toLinearMap)) : ℝ :=
  ∑ j,(inner ℂ (b j : E) (ρ (b j : E))).re

/-- The factorization's normalization is exactly the finite-rank trace,
not a new bound on ensemble weights. -/
theorem density_trace_factorization (ρ : Operator E) (k : ℕ) (hρ : 0≤ρ)
    (hk : 0<k) (hr : Module.finrank ℂ (LinearMap.range ρ.toLinearMap)=k)
    (htrace : ∀ b : OrthonormalBasis (Fin k) ℂ (LinearMap.range ρ.toLinearMap),
      densityTrace ρ b=1) :
    ∃ v : Fin k→E,ρ=∑ j,InnerProductSpace.rankOne ℂ (v j) (v j) ∧
      (∀ j,v j∈LinearMap.range ρ.toLinearMap) ∧ ∑ j,‖v j‖^2=1 := by
  obtain ⟨b,v,hv,hm,hdiag⟩ := density_factorization ρ k hρ hk hr
  refine ⟨v,hv,hm,?_⟩
  simp_rw [hdiag]
  exact htrace b

def factorStateValue {k : ℕ} (v : Fin k→E) : Operator E→ₗ[ℝ]ℝ where
  toFun A := ∑ j,(inner ℂ (v j) (A (v j))).re
  map_add' A B := by simp [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,Finset.sum_add_distrib]
  map_smul' c A := by
    simp [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.mul_re,
      Finset.mul_sum,smul_eq_mul]

def factorState {k : ℕ} (v : Fin k→E) (h : ∑ j,‖v j‖^2=1) : OperatorState E where
  value := factorStateValue v
  positive A hA := Finset.sum_nonneg (fun j _=>
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right (v j))
  normalized := by simpa [factorStateValue,inner_self_eq_norm_sq_to_K] using h

theorem factorState_acceptance {k : ℕ} (v : Fin k→E) (hv : ∑ j,‖v j‖^2=1)
    (P : Option I→Operator E) (U : ℕ→Operator E)
    (M : Operator E) (T : ℕ) (x : I→ℝ) :
    mixedAcceptance (factorState v hv) P U M T x =
      ∑ j,acceptance (fun i=>(P i).toLinearMap) (fun i=>(U i).toLinearMap)
        (v j) M.toLinearMap T x := by
  unfold mixedAcceptance factorState factorStateValue acceptance
  apply Finset.sum_congr rfl
  intro j _
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    circuitOperator_apply]
  rfl

/-- Degree-halving for an actual k-factor density, using unnormalized
columns v_j. Their direct-sum amplitude is the Hilbert-Schmidt vector. -/
theorem finite_density_amplitude (a : I→V) {k : ℕ} (v : Fin k→E)
    (hv : ∑ j,‖v j‖^2=1) (hk : 0<k)
    (P : Option I→Operator E) (U : ℕ→Operator E) (M : Operator E)
    (T m : ℕ) (hT : 0<T) (hm : 0<m)
    (hrank : Module.finrank ℂ (LinearMap.range M.toLinearMap)=m)
    (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ (G : Type _) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (J : Finset I) (g : Poly I G),
      J.card≤min (Fintype.card I)
        ⌈(K a T:ℝ)*(D T*W T)^2/((sphereA (2*m*k))^2*(ε^2*δ))⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>mixedAcceptance (factorState v hv) P U M T (source a s))
        (fun s=>min 1 (‖evaluate g (source a s)‖^2)) ε≤δ := by
  classical
  obtain ⟨A,hborn,hA,hker⟩ := effect_square_root M hM h1
  let F := LinearMap.range A.toLinearMap
  letI : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  have hc : Module.finrank ℂ F=m := (effect_sqrt_rank A M hker).trans hrank
  have hr : Module.finrank ℝ F=2*m := by rw [finrank_real_of_complex,hc]
  letI : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by rw [hr]; omega)
  have hv1 (j : Fin k) : ‖v j‖≤1 := by
    have h := Finset.single_le_sum (f:=fun j=>‖v j‖^2)
      (fun j _=>sq_nonneg _) (Finset.mem_univ j)
    rw [hv] at h
    nlinarith [norm_nonneg (v j)]
  choose p hpd hpb he using fun j : Fin k=>
    physical_amplitude_poly (fun i=>(P i).toLinearMap) (fun i=>(U i).toLinearMap)
      (v j) A.toLinearMap.rangeRestrict T hP hsum (fun i x=>(hU i x).le) (hv1 j) (fun x=>hA x)
  let G := EnsembleSpace (Fin k) F
  let pp : Poly I G := ensemblePoly p (fun _=>1)
  have hdegree : Degree T pp := ensemble_degree p _ T hpd
  have hnorm (x : I→ℝ) (hx : SignCube x) :
      ‖evaluate pp x‖^2=mixedAcceptance (factorState v hv) P U M T x := by
    rw [factorState_acceptance,show pp=ensemblePoly p (fun _=>1) from rfl,
      ensemble_norm_sq _ _ (fun _=>zero_le_one)]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_mul,he j x hx]
    exact hborn _
  have hb : Bounded pp 1 := by
    intro x hx
    have h := (mixedAcceptance_range (factorState v hv) P U M T hM h1 hP hsum hU x hx).2
    rw [← hnorm x hx] at h
    nlinarith [norm_nonneg (evaluate pp x)]
  have hdim : Module.finrank ℝ G=2*m*k := by
    change Module.finrank ℝ (EnsembleSpace (Fin k) F)=_
    rw [ensemble_finrank,hr,Fintype.card_fin]
    ring
  have hpos : 0<Module.finrank ℝ G := by rw [hdim]; positivity
  letI : FiniteDimensional ℝ G := Module.finite_of_finrank_pos hpos
  letI : Nontrivial G := Module.nontrivial_of_finrank_pos hpos
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  obtain ⟨J,g,hJ,hsupp,herr⟩ := amplitude_at_risk a pp T hT hdegree hb ε δ hε hδ
  refine ⟨G,inferInstance,inferInstance,J,g,by simpa [hdim] using hJ,hsupp,?_⟩
  simpa only [(fun s : Secret V=>hnorm (source a s) (source_sign a s))] using herr

end
end Nightfall.BinaryCharacterV1
