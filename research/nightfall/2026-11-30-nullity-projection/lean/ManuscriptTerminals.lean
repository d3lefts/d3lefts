import ManuscriptBridges

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- The scalar query exponent with an explicit depth-independent
constant; the exact finite estimate remains in tensor_fiber_upper. -/
theorem scalar_tensor_budget (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L) (d : ℕ) (hd : 1≤d) (B η : ℝ) (hη : 0<η) :
    (K (fun i=>pureTensor (rows i)) d:ℝ)*(D d*W d*B)^2/(4*η)≤
      (tensorDepthConstant q d:ℝ)*(D d*W d*B)^2/4*(L:ℝ)^(d-1)/η := by
  have h := tensor_fiber_depth rows hi hq hL hd
  have hc : (K (fun i=>pureTensor (rows i)) d:ℝ)≤
      (tensorDepthConstant q d:ℝ)*(L:ℝ)^(d-1) := by exact_mod_cast h
  calc
    _ ≤ ((tensorDepthConstant q d:ℝ)*(L:ℝ)^(d-1))*(D d*W d*B)^2/(4*η) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by positivity)
    _ = _ := by ring

theorem rank_tensor_budget (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L) (d r : ℕ) (hd : 1≤d) (hr : 0<r)
    (B η : ℝ) (hη : 0<η) :
    (K (fun i=>pureTensor (rows i)) d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*η)≤
      (tensorDepthConstant q d:ℝ)*(D d*W d*B)^2*Real.pi/8*
        (r:ℝ)*(L:ℝ)^(d-1)/η := by
  have h := scalar_tensor_budget rows hi hq hL d hd B η hη
  have ha := sphereA_pos r hr
  have hg := sphereA_inv_sq_bound r hr
  have hnonneg : 0≤(tensorDepthConstant q d:ℝ)*(D d*W d*B)^2/4*(L:ℝ)^(d-1)/η := by positivity
  calc
    _ = ((K (fun i=>pureTensor (rows i)) d:ℝ)*(D d*W d*B)^2/(4*η))*(sphereA r)⁻¹^2 := by
      field_simp; ring
    _ ≤ ((tensorDepthConstant q d:ℝ)*(D d*W d*B)^2/4*(L:ℝ)^(d-1)/η)*(sphereA r)⁻¹^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ ((tensorDepthConstant q d:ℝ)*(D d*W d*B)^2/4*(L:ℝ)^(d-1)/η)*(Real.pi*(r:ℝ)/2) :=
      mul_le_mul_of_nonneg_left hg hnonneg
    _ = _ := by ring

theorem amplitude_tensor_budget (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L) (T m k : ℕ) (hT : 0<T) (hm : 0<m) (hk : 0<k)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    (K (fun i=>pureTensor (rows i)) T:ℝ)*(D T*W T)^2/
      ((sphereA (2*m*k))^2*(ε^2*δ))≤
      (tensorDepthConstant q T:ℝ)*(D T*W T)^2*Real.pi*
        (m:ℝ)*(k:ℝ)*(L:ℝ)^(T-1)/(ε^2*δ) := by
  have h := rank_tensor_budget rows hi hq hL T (2*m*k) hT (by positivity)
    1 (ε^2*δ/4) (by positivity)
  have ha := sphereA_pos (2*m*k) (by positivity)
  have hleft : (K (fun i=>pureTensor (rows i)) T:ℝ)*(D T*W T*1)^2/
      (4*(sphereA (2*m*k))^2*(ε^2*δ/4)) =
      (K (fun i=>pureTensor (rows i)) T:ℝ)*(D T*W T)^2/
        ((sphereA (2*m*k))^2*(ε^2*δ)) := by field_simp; ring
  rw [hleft] at h
  convert h using 1
  push_cast
  field_simp
  ring

section GeneralAmplitude
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Acceptance via a covariance-tail amplitude estimator, with no
assumption that the entire output space has finite rank. -/
theorem amplitude_covariance_observation (a : I→V) (p : Poly I E)
    (d r : ℕ) (P : E→ₗ[ℝ]E) (hd : 0<d) (hr : 0<r)
    (hp : Degree d p) (hb : Bounded p 1)
    (hrank : Module.finrank ℝ (LinearMap.range P)=r)
    (hP : ∀ x,P(P x)=P x) (horth : ∀ x y,inner ℝ (P x) (y-P y)=0)
    (hcontract : ∀ x,‖P x‖≤‖x‖) (η ε δ : ℝ)
    (hη : 0<η) (hε : 0<ε) (hδ : 0<δ)
    (htail : covarianceTail a p P+η≤ε^2*δ/4) :
    ∃ J : Finset I,∃ g : Poly I E,
      J.card≤min (Fintype.card I)
        ⌈(K a d:ℝ)*(D d*W d)^2/(4*(sphereA r)^2*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>‖evaluate p (source a s)‖^2)
        (fun s=>min 1 (‖evaluate g (source a s)‖^2)) ε≤δ := by
  obtain ⟨J,g,hJ,hg,herr⟩ := hilbert_at_risk a p d r P hd hr 1 η
    (by norm_num) hη hp hb hrank hP horth hcontract
  refine ⟨J,g,by simpa using hJ,hg,?_⟩
  apply secret_markov a _ _ ε δ hε
  have h := expect_mono (secretLaw V)
    (fun s=>(‖evaluate p (source a s)‖^2-min 1 (‖evaluate g (source a s)‖^2))^2)
    (fun s=>4*‖evaluate p (source a s)-evaluate g (source a s)‖^2)
    (fun s=>amplitude_clip_squared _ _ (hb _ (source_sign a s)))
  rw [expect_smul,secret_expect,secret_expect] at h
  have hrisk : average (fun s=>‖evaluate p (source a s)-evaluate g (source a s)‖^2)
      ≤ε^2*δ/4 := herr.trans htail
  linarith
end GeneralAmplitude

section Physical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Finite-rank trace pairing in any basis of the density image.
The rank-one factorization, rather than an ensemble assumption, gives
the state functional used in the amplitude proof. -/
theorem density_trace_pairing {k : ℕ} (ρ : Operator E) (v : Fin k→E)
    (hv : ρ=∑ j,InnerProductSpace.rankOne ℂ (v j) (v j))
    (hmem : ∀ j,v j∈LinearMap.range ρ.toLinearMap)
    (b : OrthonormalBasis (Fin k) ℂ (LinearMap.range ρ.toLinearMap))
    (A : Operator E) :
    (∑ i,(inner ℂ (b i : E) (ρ (A (b i : E)))).re)=
      factorStateValue v A := by
  classical
  have happly (x : E) : ρ x=∑ j,InnerProductSpace.rankOne ℂ (v j) (v j) x := by
    simpa [ContinuousLinearMap.sum_apply] using congrArg (fun f : Operator E=>f x) hv
  change (∑ i,(inner ℂ (b i : E) (ρ (A (b i : E)))).re)=
    ∑ j,(inner ℂ (v j) (A (v j))).re
  simp only [happly,inner_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let z : LinearMap.range ρ.toLinearMap := ⟨v j,hmem j⟩
  have hrepr := congrArg Subtype.val (b.sum_repr z)
  change (∑ i,b.repr z i • (b i : E))=v j at hrepr
  have he : (∑ i,inner ℂ (b i : E) (v j) • (b i : E))=v j := by
    simpa [OrthonormalBasis.repr_apply_apply] using hrepr
  rw [←Complex.re_sum]
  congr 1
  calc
    _ = ∑ i,inner ℂ (b i : E) (v j)*inner ℂ (v j) (A (b i : E)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [InnerProductSpace.rankOne_apply,inner_smul_right]
      ring
    _ = inner ℂ (v j) (A (∑ i,inner ℂ (b i : E) (v j) • (b i : E))) := by
      simp [map_sum,map_smul,inner_sum,inner_smul_right]
    _ = _ := by rw [he]

/-- Corollary 6.2 with the physical mixed operator state and explicit
tensor-depth count, capped by the number of original labels. -/
theorem tensor_mixed_scalar_terminal (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L)
    (ω : OperatorState E) (P : Option I→Operator E) (U : ℕ→Operator E)
    (M : Operator E) (T : ℕ) (hT : 0<T) (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I)
        ⌈(tensorDepthConstant q (2*T):ℝ)*(D (2*T)*W (2*T))^2/4*
          (L:ℝ)^(2*T-1)/(ε^2*δ)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad (fun i=>pureTensor (rows i))
        (fun s=>mixedAcceptance ω P U M T (source (fun i=>pureTensor (rows i)) s))
        (fun s=>clip01 (evaluate g (source (fun i=>pureTensor (rows i)) s))) ε≤δ := by
  obtain ⟨J,g,hJ,hg,herr⟩ := arbitrary_mixed_simulation (fun i=>pureTensor (rows i))
    ω P U M T hT hM h1 hP hsum hU ε δ hε hδ
  have h := scalar_tensor_budget rows hi hq hL (2*T) (by omega) 1
    (ε^2*δ) (by positivity)
  simp only [mul_one] at h
  exact ⟨J,g,hJ.trans (min_le_min_left _ (Nat.ceil_mono h)),hg,herr⟩

/-- Corollary 6.3 for a trace-one positive density operator of actual
rank k and an effect of rank m, with the explicit tensor exponent.
The output is the same original-coordinate estimator for its trace
functional in every orthonormal basis of the density image. -/
theorem tensor_finite_density_terminal (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L)
    (ρ : Operator E) (k : ℕ) (hρ : 0≤ρ) (hk : 0<k)
    (hrho : Module.finrank ℂ (LinearMap.range ρ.toLinearMap)=k)
    (htrace : ∀ b : OrthonormalBasis (Fin k) ℂ (LinearMap.range ρ.toLinearMap),densityTrace ρ b=1)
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
        ⌈(tensorDepthConstant q T:ℝ)*(D T*W T)^2*Real.pi*
          (m:ℝ)*(k:ℝ)*(L:ℝ)^(T-1)/(ε^2*δ)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      ∀ b : OrthonormalBasis (Fin k) ℂ (LinearMap.range ρ.toLinearMap),
      sourceBad (fun i=>pureTensor (rows i))
        (fun s=>∑ i,(inner ℂ (b i : E)
          (ρ ((star (circuitOperator P U T (source (fun i=>pureTensor (rows i)) s))*
            M*circuitOperator P U T (source (fun i=>pureTensor (rows i)) s)) (b i : E)))).re)
        (fun s=>min 1 (‖evaluate g (source (fun i=>pureTensor (rows i)) s)‖^2)) ε≤δ := by
  obtain ⟨v,hv,hmem,hnorm⟩ := density_trace_factorization ρ k hρ hk hrho htrace
  obtain ⟨G,ng,ip,J,g,hJ,hg,herr⟩ := finite_density_amplitude (fun i=>pureTensor (rows i))
    v hnorm hk P U M T m hT hm hrank hM h1 hP hsum hU ε δ hε hδ
  letI := ng
  letI := ip
  have h := amplitude_tensor_budget rows hi hq hL T m k hT hm hk ε δ hε hδ
  refine ⟨G,ng,ip,J,g,hJ.trans (min_le_min_left _ (Nat.ceil_mono h)),hg,?_⟩
  intro b
  simp_rw [density_trace_pairing ρ v hv hmem b]
  exact herr

/-- Pure-state corollary has no hidden purification multiplier. -/
theorem tensor_pure_amplitude_terminal (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L)
    (P : Option I→E→ₗ[ℂ]E) (U : ℕ→E→ₗ[ℂ]E) (ψ : E)
    (M : Operator E) (T m : ℕ) (hT : 0<T) (hm : 0<m)
    (hrank : Module.finrank ℂ (LinearMap.range M.toLinearMap)=m)
    (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖≤‖x‖)
    (hψ : ‖ψ‖≤1) (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ (G : Type _) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (J : Finset I) (g : Poly I G),
      J.card≤min (Fintype.card I)
        ⌈(tensorDepthConstant q T:ℝ)*(D T*W T)^2*Real.pi*
          (m:ℝ)*(L:ℝ)^(T-1)/(ε^2*δ)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad (fun i=>pureTensor (rows i))
        (fun s=>acceptance P U ψ M.toLinearMap T (source (fun i=>pureTensor (rows i)) s))
        (fun s=>min 1 (‖evaluate g (source (fun i=>pureTensor (rows i)) s)‖^2)) ε≤δ := by
  obtain ⟨G,ng,ip,J,g,hJ,hg,herr⟩ := physical_finite_rank_simulation
    (fun i=>pureTensor (rows i)) P U ψ M T m hT hm hrank hM h1 hP hsum hU hψ ε δ hε hδ
  letI := ng
  letI := ip
  have h := amplitude_tensor_budget rows hi hq hL T m 1 hT hm (by decide) ε δ hε hδ
  simp only [mul_one,Nat.cast_one] at h
  exact ⟨G,ng,ip,J,g,hJ.trans (min_le_min_left _ (Nat.ceil_mono h)),hg,herr⟩

end Physical
end
end Nightfall.BinaryCharacterV1
