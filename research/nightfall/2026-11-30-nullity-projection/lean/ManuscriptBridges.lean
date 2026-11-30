import FiniteDensity
import Mathlib.Data.Nat.Choose.Bounds

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- Uniform secret pushforward: translation gives a bijection of every
two nonempty character-source fibers, including non-spanning labels. -/
theorem source_fiber_card (a : I→V) (s t : Secret V) :
    (univ.filter (fun u : Secret V=>source a u=source a s)).card =
      (univ.filter (fun u : Secret V=>source a u=source a t)).card := by
  classical
  have hs (u v : Secret V) (i : I) : source a (u+v) i=source a u i*source a v i :=
    character_shift u v (a i)
  have hss (u : Secret V) (i : I) : source a u i*source a u i=1 :=
    sign_square _ (source_sign a u) i
  let e : Secret V ≃ Secret V :=
    { toFun := fun u=>u+s+t
      invFun := fun u=>u-t-s
      left_inv := by intro u; abel
      right_inv := by intro u; abel }
  have hmap (u : Secret V) :
      source a u=source a s ↔ source a (e u)=source a t := by
    constructor
    · intro hu
      funext i
      change source a (u+s+t) i=_
      rw [hs,hs,hu,hss,one_mul]
    · intro hu
      funext i
      have he := congrFun hu i
      change source a (u+s+t) i=source a t i at he
      rw [hs,hs] at he
      have ht : source a t i≠0 := by rcases source_sign a t i with h|h <;> simp [h]
      have h1 := mul_right_cancel₀ ht (show (source a u i*source a s i)*source a t i=1*source a t i by simpa using he)
      calc
        source a u i=source a u i*(source a s i*source a s i) := by rw [hss,mul_one]
        _ = source a s i := by rw [←mul_assoc,h1,one_mul]
  let E₁ := univ.filter (fun u : Secret V=>source a u=source a s)
  let E₂ := univ.filter (fun u : Secret V=>source a u=source a t)
  have he : E₁.map e.toEmbedding=E₂ := by
    ext u
    constructor
    · intro hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hmap v).1 (Finset.mem_filter.mp hv).2⟩
    · intro hu
      refine Finset.mem_map.mpr ⟨e.symm u,?_,e.apply_symm_apply u⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(hmap (e.symm u)).2 ?_⟩
      simpa using (Finset.mem_filter.mp hu).2
  rw [←he,Finset.card_map]

/-- Restricted pure-tensor labels use precisely their independent
supports, with no extra coordinate read or duplicated label. -/
theorem restricted_pure_labels (rows : I→PureRow q L) (hi : Function.Injective rows) :
    Function.Injective (fun i=>pureTensor (rows i)) ∧ ∀ i,pureTensor (rows i)≠0 :=
  ⟨pureTensor_injective.comp hi,fun i=>pureTensor_nonzero (rows i)⟩

theorem tensor_depth_lower_comparison (q L d : ℕ)
    (hq : 2≤q) (hL : 1≤L) (hd : 1≤d) (hlarge : 2*(d-1)≤L) :
    (L:ℝ)^(d-1)/(2^(d-1)*((d-1).factorial:ℝ))≤
      (K (fun row : PureRow q L=>pureTensor row) d:ℝ) := by
  let j := d-1
  have hj : j≤L := by dsimp [j]; omega
  have hp : ((L:ℝ)/2)^j≤((L+1-j:ℕ):ℝ)^j := by
    apply pow_le_pow_left₀ (by positivity)
    have hcast : ((L+1-j:ℕ):ℝ)=(L:ℝ)+1-(j:ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    rw [hcast]
    have h : 2*(j:ℝ)≤(L:ℝ) := by exact_mod_cast hlarge
    linarith
  have hf : 0<(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hch := Nat.pow_le_choose (α:=ℝ) j L
  have hlow := tensor_fiber_lower hq hL hd hj
  have hl : (L.choose j:ℝ)≤(K (fun row : PureRow q L=>pureTensor row) d:ℝ) := by exact_mod_cast hlow
  calc
    _ = ((L:ℝ)/2)^j/(j.factorial:ℝ) := by simp [j,div_pow,div_div]
    _ ≤ ((L+1-j:ℕ):ℝ)^j/(j.factorial:ℝ) := div_le_div_of_nonneg_right hp hf.le
    _ ≤ _ := hch.trans hl

section RealHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem basisProjection_properties {J : Type*} [Fintype J] [DecidableEq J]
    (b : OrthonormalBasis J ℝ E) (S : Finset J) :
    Module.finrank ℝ (LinearMap.range (basisProjection b S))=S.card ∧
    (∀ x,basisProjection b S (basisProjection b S x)=basisProjection b S x) ∧
    (∀ x y,inner ℝ (basisProjection b S x) (y-basisProjection b S y)=0) ∧
    (∀ x,‖basisProjection b S x‖≤‖x‖) := by
  classical
  let P := basisProjection b S
  have hspan : LinearMap.range P=Submodule.span ℝ (Set.range (fun j : S=>b j.val)) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [basisProjection_apply]
      apply Submodule.sum_mem
      intro j hj
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      refine ⟨b j.val,?_⟩
      apply b.repr.injective
      ext i
      rw [basisProjection_repr]
      by_cases hi : i∈S
      · simp [hi]
      · have hne : i≠j.val := fun h=>hi (h.symm ▸ j.property)
        simp [hi,b.repr_self,hne,Ne.symm hne]
  have hli : LinearIndependent ℝ (fun j : S=>b j.val) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  refine ⟨?_,?_,?_,?_⟩
  · rw [show basisProjection b S=P from rfl,hspan,finrank_span_eq_card hli,Fintype.card_coe]
  · intro x
    apply b.repr.injective
    ext i
    rw [basisProjection_repr,basisProjection_repr]
    by_cases hi : i∈S <;> simp [hi]
  · intro x y
    rw [←b.repr.inner_map_map,map_sub]
    change ∑ j,(b.repr (P x) j)*(b.repr y j-b.repr (P y) j)=0
    apply Finset.sum_eq_zero
    intro j _
    rw [basisProjection_repr,basisProjection_repr]
    by_cases hj : j∈S <;> simp [hj]
  · intro x
    have h : ‖P x‖^2≤‖x‖^2 := by
      rw [←b.repr.norm_map (P x),←b.repr.norm_map x,
        EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_le_sum
      intro j _
      rw [basisProjection_repr]
      by_cases hj : j∈S <;> simp [hj,sq_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The exact theorem for a leading covariance eigenspace, with the
discarded eigenvalues as its explicit risk term. -/
theorem leading_covariance_observation [FiniteDimensional ℝ E] (a : I→V)
    (p : Poly I E) (d r : ℕ) (hd : 0<d) (hr : 0<r)
    (hrle : r≤Module.finrank ℝ E) (B η : ℝ) (hB : 0<B) (hη : 0<η)
    (hp : Degree d p) (hb : Bounded p B) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (λ : Fin (Module.finrank ℝ E)→ℝ) (J : Finset I) (g : Poly I E),
      Antitone λ ∧ (∀ i,0≤λ i) ∧
      (∀ i,sourceCovariance a p (b i)=λ i • b i) ∧
      J.card≤min (Fintype.card I)
        ⌈(K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceRisk a p g≤(∑ i : Fin (Module.finrank ℝ E) with r≤i.val,λ i)+η := by
  classical
  obtain ⟨b,λ,hsort,hn,he⟩ := covariance_eigenbasis a p
  let S := univ.filter (fun i : Fin (Module.finrank ℝ E)=>i.val<r)
  have hS : S.card=r := by
    let f : Fin r ↪ Fin (Module.finrank ℝ E) :=
      ⟨Fin.castLE hrle,Fin.castLE_injective hrle⟩
    have hEq : S=(univ : Finset (Fin r)).map f := by
      ext i
      constructor
      · intro hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact Finset.mem_map.mpr ⟨⟨i.val,hi'⟩,Finset.mem_univ _,by ext; rfl⟩
      · intro hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩
    rw [hEq,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  obtain ⟨hrank,hP,ho,hc⟩ := basisProjection_properties b S
  rw [hS] at hrank
  obtain ⟨J,g,hJ,hg,ht⟩ := hilbert_at_risk a p d r (basisProjection b S)
    hd hr B η hB hη hp hb hrank hP ho hc
  rw [covariance_tail_eigenvalues a p b λ S he] at ht
  have hcomp : univ\S=univ.filter (fun i : Fin (Module.finrank ℝ E)=>r≤i.val) := by
    ext i; simp [S,not_lt]
  rw [hcomp] at ht
  exact ⟨b,λ,J,g,hsort,hn,he,hJ,hg,ht⟩

/-- Restriction to the finite span of the coefficients, with exact
evaluation. This establishes the finite-dimensional reduction used
by the covariance construction, even for infinite-dimensional H. -/
theorem finite_coefficient_span (p : Poly I E) :
    ∃ (F : Submodule ℝ E) (_ : FiniteDimensional ℝ F) (g : Poly I F),
      ∀ x, (evaluate g x : E)=evaluate p x := by
  let F := Submodule.span ℝ (Set.range p)
  haveI : FiniteDimensional ℝ F :=
    Submodule.finiteDimensional_span_of_finite ℝ (Set.finite_range p)
  let g : Poly I F := fun S=>⟨p S,Submodule.subset_span ⟨S,rfl⟩⟩
  refine ⟨F,inferInstance,g,?_⟩
  intro x
  exact (eval_map F.subtype g x).symm

end RealHilbert

/-- Degree-k moments are exactly sufficient for equality of polynomial
expectations; the unclipped squared loss uses k=2d. -/
theorem matched_moment_expect (μ ν : Law (SignAssignment I)) (k : ℕ)
    (h : ∀ S : Finset I,S.card≤k→
      expect μ (fun x=>cubeMonomial S (toSigns x))=
      expect ν (fun x=>cubeMonomial S (toSigns x)))
    (p : Poly I ℝ) (hp : Degree k p) :
    expect μ (fun x=>evaluate p (toSigns x))=
      expect ν (fun x=>evaluate p (toSigns x)) := by
  have he (λ : Law (SignAssignment I)) :
      expect λ (fun x=>evaluate p (toSigns x))=
        ∑ S : Finset I,p S*expect λ (fun x=>cubeMonomial S (toSigns x)) := by
    unfold expect evaluate cubeMonomial
    simp only [smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,he]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : S.card≤k
  · rw [h S hs]
  · simp [hp S (Nat.lt_of_not_ge hs)]

theorem matched_loss_expect (μ ν : Law (SignAssignment I)) (d : ℕ)
    (h : ∀ S : Finset I,S.card≤2*d→
      expect μ (fun x=>cubeMonomial S (toSigns x))=
      expect ν (fun x=>cubeMonomial S (toSigns x)))
    (p g : Poly I ℝ) (hp : Degree d p) (hg : Degree d g) :
    expect μ (fun x=>(evaluate p (toSigns x)-evaluate g (toSigns x))^2)=
      expect ν (fun x=>(evaluate p (toSigns x)-evaluate g (toSigns x))^2) := by
  obtain ⟨hpoly,hd,he⟩ := loss_test d p g hp hg
  simpa only [(fun x : SignAssignment I=>he (toSigns x) (toSigns_cube x))] using
    matched_moment_expect μ ν (2*d) h hpoly hd

end
end Nightfall.BinaryCharacterV1
