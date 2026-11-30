import ExactScope
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sourceMean (a : I→V) (p : Poly I E) : E :=
  (Fintype.card (Secret V):ℝ)⁻¹ • ∑ s : Secret V,evaluate p (source a s)

def centered (a : I→V) (p : Poly I E) (s : Secret V) : E :=
  evaluate p (source a s)-sourceMean a p

def covarianceTail (a : I→V) (p : Poly I E) (P : E→ₗ[ℝ]E) : ℝ :=
  (∑ s : Secret V,‖centered a p s-P (centered a p s)‖^2) /
    (Fintype.card (Secret V):ℝ)

theorem covarianceTail_nonneg (a : I→V) (p : Poly I E) (P : E→ₗ[ℝ]E) :
    0≤covarianceTail a p P := by unfold covarianceTail; positivity

theorem covarianceTail_expand (a : I→V) (p : Poly I E) (P : E→ₗ[ℝ]E) :
    covarianceTail a p P =
      (∑ s : Secret V,‖(evaluate p (source a s)-P(evaluate p (source a s)))-
        (sourceMean a p-P(sourceMean a p))‖^2)/(Fintype.card (Secret V):ℝ) := by
  unfold covarianceTail centered
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [map_sub]
  congr 2
  abel

theorem depends_only_on (g : Poly I E) (J : Finset I)
    (hg : ∀ S,¬S⊆J→g S=0) (x y : I→ℝ) (hxy : ∀ i∈J,x i=y i) :
    evaluate g x=evaluate g y := by
  classical
  unfold evaluate
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : S⊆J
  · congr 1
    exact Finset.prod_congr rfl (fun i hi=>hxy i (hs hi))
  · simp [hg S hs]

def readEstimator (J : Finset I) (g : Poly I E) (y : J→ℝ) : E :=
  evaluate g (fun i=>if hi:i∈J then y ⟨i,hi⟩ else 0)

theorem readEstimator_exact (J : Finset I) (g : Poly I E)
    (hg : ∀ S,¬S⊆J→g S=0) (x : I→ℝ) :
    readEstimator J g (fun i=>x i.val)=evaluate g x := by
  unfold readEstimator
  apply depends_only_on g J hg
  intro i hi
  simp [hi]

/-- Full ceiling version of Theorem 6.1, with original-coordinate estimator
and exact all-read fallback. The covariance tail is the discarded variance
of the actual projection rather than an independent risk hypothesis. -/
theorem hilbert_at_risk (a : I→V) (p : Poly I E) (d r : ℕ)
    (P : E→ₗ[ℝ]E) (hd : 0<d) (hr : 0<r)
    (B η : ℝ) (hB : 0<B) (hη : 0<η)
    (hp : Degree d p) (hb : Bounded p B)
    (hrank : Module.finrank ℝ (LinearMap.range P)=r)
    (hP : ∀ x,P(P x)=P x) (horth : ∀ x y,inner ℝ (P x) (y-P y)=0)
    (hcontract : ∀ x,‖P x‖≤‖x‖) :
    ∃ J : Finset I,∃ g : Poly I E,
      J.card≤min (Fintype.card I)
        ⌈(K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceRisk a p g≤covarianceTail a p P+η := by
  let C := (K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2)
  let Q := ⌈C/η⌉₊
  have hk := K_ge_one a d
  have hD : 0<D d := by unfold D; positivity
  have hW : 0<W d := lt_of_lt_of_le zero_lt_one (W_ge_one d)
  have ha := sphereA_pos r hr
  have hC : 0<C := by dsimp [C]; positivity
  have hceil : C/η≤(Q:ℝ) := Nat.le_ceil _
  have hQ : 0<Q := by
    by_contra! h
    have hz : Q=0 := by omega
    rw [hz,Nat.cast_zero] at hceil
    exact (not_lt_of_ge hceil) (by positivity)
  have he : Q=⌈(K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*η)⌉₊ := by
    dsimp [Q,C]
    rw [div_div]
  rw [← he]
  by_cases hsmall : Q<Fintype.card I
  · obtain ⟨J,g,hJ,hsupp,herr⟩ :=
      observation_projected a p d Q r hd hQ hsmall hr B hp hb P hrank hP horth hcontract
    refine ⟨J,g,by simp [hJ,min_eq_right hsmall.le],hsupp,?_⟩
    have hce := (div_le_iff₀ hη).mp hceil
    have hdiv : C/(Q:ℝ)≤η := (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hce)
    rw [covarianceTail_expand]
    dsimp [sourceMean]
    apply herr.trans
    have heq : (K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*Q)=C/(Q:ℝ) := by
      dsimp [C]; rw [div_div]
    rw [heq]
    exact add_le_add_left hdiv _
  · refine ⟨univ,p,by simp [min_eq_left (Nat.le_of_not_gt hsmall)],?_,?_⟩
    · intro S hS
      exact (hS (Finset.subset_univ S)).elim
    · have hnonneg := covarianceTail_nonneg a p P
      simp [sourceRisk]
      linarith

/-- Actual covariance operator of the centered finite source law. -/
def sourceCovariance (a : I→V) (p : Poly I E) : E→ₗ[ℝ]E :=
  (Fintype.card (Secret V):ℝ)⁻¹ •
    ∑ s : Secret V,(innerₗ ℝ (centered a p s)).smulRight (centered a p s)

theorem covariance_apply (a : I→V) (p : Poly I E) (x : E) :
    sourceCovariance a p x =
      (Fintype.card (Secret V):ℝ)⁻¹ •
      ∑ s : Secret V,inner ℝ (centered a p s) x • centered a p s := by
  simp [sourceCovariance,LinearMap.sum_apply,LinearMap.smulRight_apply]

theorem covariance_symmetric (a : I→V) (p : Poly I E) :
    (sourceCovariance a p).IsSymmetric := by
  intro x y
  rw [covariance_apply,covariance_apply,real_inner_smul_left,real_inner_smul_right,
    sum_inner,inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x (centered a p s)]
  ring

theorem covariance_quadratic (a : I→V) (p : Poly I E) (x : E) :
    inner ℝ x (sourceCovariance a p x)=
      (∑ s : Secret V,(inner ℝ x (centered a p s))^2)/(Fintype.card (Secret V):ℝ) := by
  rw [covariance_apply,real_inner_smul_right,inner_sum,div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [real_inner_smul_right,real_inner_comm (centered a p s) x,pow_two]

/-- Covariance eigenbasis identification, including sorted eigenvalues;
the finite-dimensional spectral theorem is the pinned library result. -/
theorem covariance_eigenbasis [FiniteDimensional ℝ E] (a : I→V) (p : Poly I E) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (λ : Fin (Module.finrank ℝ E)→ℝ),
      Antitone λ ∧ (∀ i,0≤λ i) ∧
      ∀ i,sourceCovariance a p (b i)=λ i • b i := by
  let C := sourceCovariance a p
  have hsym : C.IsSymmetric := covariance_symmetric a p
  let b := hsym.eigenvectorBasis (n:=Module.finrank ℝ E) rfl
  let λ := hsym.eigenvalues (n:=Module.finrank ℝ E) rfl
  refine ⟨b,λ,hsym.eigenvalues_antitone rfl,?_,?_⟩
  · intro i
    have he := hsym.apply_eigenvectorBasis (n:=Module.finrank ℝ E) rfl i
    have hq := covariance_quadratic a p (b i)
    change inner ℝ (b i) (C (b i))=_ at hq
    rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one i] at hq
    rw [one_pow,mul_one] at hq
    exact hq.ge.trans' (by positivity)
  · intro i
    exact hsym.apply_eigenvectorBasis rfl i

def basisProjection {J : Type*} [Fintype J] [DecidableEq J]
    (b : OrthonormalBasis J ℝ E) (S : Finset J) : E→ₗ[ℝ]E :=
  ∑ j∈S,(innerₗ ℝ (b j)).smulRight (b j)

theorem basisProjection_apply {J : Type*} [Fintype J] [DecidableEq J]
    (b : OrthonormalBasis J ℝ E) (S : Finset J) (x : E) :
    basisProjection b S x=∑ j∈S,inner ℝ (b j) x • b j := by
  simp [basisProjection,LinearMap.sum_apply,LinearMap.smulRight_apply]

theorem basisProjection_repr {J : Type*} [Fintype J] [DecidableEq J]
    (b : OrthonormalBasis J ℝ E) (S : Finset J) (x : E) (j : J) :
    b.repr (basisProjection b S x) j=if j∈S then b.repr x j else 0 := by
  classical
  rw [basisProjection_apply]
  simp only [map_sum,map_smul,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    b.repr_self,EuclideanSpace.single_apply]
  by_cases hj : j∈S
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp [b.repr_apply_apply]
    · intro i _ hi
      simp [hi,Ne.symm hi]
    · exact fun h=>False.elim (h hj)
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i≠j := fun he=>hj (he ▸ hi)
    simp [hne,Ne.symm hne]

theorem covariance_tail_eigenvalues {J : Type*} [Fintype J] [DecidableEq J]
    (a : I→V) (p : Poly I E) (b : OrthonormalBasis J ℝ E)
    (λ : J→ℝ) (S : Finset J)
    (he : ∀ j,sourceCovariance a p (b j)=λ j • b j) :
    covarianceTail a p (basisProjection b S)=∑ j∈univ\S,λ j := by
  classical
  have hres (x : E) : ‖x-basisProjection b S x‖^2 =
      ∑ j∈univ\S,(inner ℝ (b j) x)^2 := by
    rw [← b.repr.norm_map,EuclideanSpace.real_norm_sq_eq]
    simp only [map_sub,PiLp.sub_apply,basisProjection_repr]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j∈S <;> simp [hj,b.repr_apply_apply]
  unfold covarianceTail
  simp_rw [hres]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← covariance_quadratic,he j,real_inner_smul_right,
    real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one j]
  ring

end
end Nightfall.BinaryCharacterV1
