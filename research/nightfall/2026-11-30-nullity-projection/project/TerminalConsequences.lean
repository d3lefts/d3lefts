import TransferAssembly

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem tensor_upper_terminal (q L d : ℕ) : TensorUpperClaim q L d := by
  intro I _ _ rows hi hq hL hd
  exact tensor_fiber_upper rows hi hq hL hd

theorem tensor_lower_terminal (q L d : ℕ) : TensorLowerClaim q L d := by
  intro hq hL hd hs
  exact tensor_fiber_lower hq hL hd hs

def tensorDepthConstant (q d : ℕ) : ℕ :=
  bellNumber (d+1)*d*(∑ v∈range (d+1),(d*(2^q-1)^(2*d-2)).choose v)

/-- Explicit uniform polynomial depth bound; the constant depends only
on q and d. -/
theorem tensor_depth_bound (q L d : ℕ) (hL : 1≤L) (hd : 1≤d) :
    tensorFiberUpper q L d≤tensorDepthConstant q d*L^(d-1) := by
  have hs : (∑ j∈range (min L (d-1)+1),L.choose j)≤d*L^(d-1) := by
    calc
      _ ≤ ∑ j∈range (min L (d-1)+1),L^(d-1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hh : j≤d-1 := by
          have hm := Finset.mem_range.mp hj
          omega
        exact (Nat.choose_le_pow L j).trans (Nat.pow_le_pow_right hL hh)
      _ = (min L (d-1)+1)*L^(d-1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  unfold tensorFiberUpper tensorDepthConstant
  calc
    _ ≤ bellNumber (d+1)*(d*L^(d-1))*
        (∑ v∈range (d+1),(d*(2^q-1)^(2*d-2)).choose v) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by ring

theorem tensor_fiber_depth (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L) (hd : 1≤d) :
    K (fun i=>pureTensor (rows i)) d≤tensorDepthConstant q d*L^(d-1) :=
  (tensor_fiber_upper rows hi hq hL hd).trans (tensor_depth_bound q L d hL hd)

section ZeroCases
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem zero_bound_on_source (a : I→V) (p : Poly I E) (hb : Bounded p 0) :
    ∀ s,evaluate p (source a s)=0 := by
  intro s
  exact norm_eq_zero.mp (le_antisymm (hb _ (source_sign a s)) (norm_nonneg _))

def constantPoly (c : E) : Poly I E := fun S=>if S=∅ then c else 0

theorem constant_eval (c : E) (x : I→ℝ) : evaluate (constantPoly c) x=c := by
  classical
  unfold evaluate constantPoly
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    simp [hS]
  · simp

theorem degree_zero_no_reads (a : I→V) (p : Poly I E) (hp : Degree 0 p) :
    sourceRisk a p (constantPoly (p ∅))=0 := by
  simp [sourceRisk,constant_eval,degree_zero_constant p hp]

theorem bound_zero_no_reads (a : I→V) (p : Poly I E) (hb : Bounded p 0) :
    sourceRisk a p (constantPoly (0:E))=0 := by
  simp [sourceRisk,constant_eval,zero_bound_on_source a p hb]

/-- The r=0 estimator is literally the known source mean. Its risk is
the full covariance tail, with no observed coordinates. -/
theorem mean_no_reads (a : I→V) (p : Poly I E) :
    let μ : E := (Fintype.card (Secret V):ℝ)⁻¹ • ∑ s : Secret V,evaluate p (source a s)
    sourceRisk a p (constantPoly μ)=
      (∑ s : Secret V,‖evaluate p (source a s)-μ‖^2)/(Fintype.card (Secret V):ℝ) := by
  dsimp
  simp [sourceRisk,constant_eval]
end ZeroCases

section Ensemble
variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype A]

/-- Scalar mixed-state terminal for a finite convex ensemble. -/
theorem physical_ensemble_simulation (a : I→V)
    (P : Option I→E→ₗ[ℂ]E) (U : ℕ→E→ₗ[ℂ]E)
    (ψ : A→E) (w : A→ℝ) (effect : E→ₗ[ℂ]E) (T : ℕ) (hT : 0<T)
    (hP : ∀ x a b,a≠b→inner ℂ (P a x) (P b x)=0)
    (hsum : ∀ x,∑ a,P a x=x) (hU : ∀ k x,‖U k x‖≤‖x‖)
    (hψ : ∀ j,‖ψ j‖≤1) (hE : ∀ x,‖effect x‖≤‖x‖)
    (hpos : ∀ x,0≤(inner ℂ x (effect x)).re)
    (hw : ∀ j,0≤w j) (hm : ∑ j,w j=1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) ⌈(K a (2*T):ℝ)*(D (2*T)*W (2*T))^2/(4*(ε^2*δ))⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>∑ j,w j*acceptance P U (ψ j) effect T (source a s))
        (fun s=>clip01 (evaluate g (source a s))) ε≤δ := by
  obtain ⟨p,hp,he⟩ := physical_ensemble_poly P U ψ w effect T hP hsum hU hψ hE hpos hw hm
  obtain ⟨J,g,hJ,hg,herr⟩ := bounded_scalar_acceptance_simulation a p (2*T) (by omega) hp
    (fun x hx=>(he x hx).2) ε δ hε hδ
  refine ⟨J,g,hJ,hg,?_⟩
  simpa only [(fun s : Secret V=>(he (source a s) (source_sign a s)).1)] using herr

/-- Complement estimation preserves the error event exactly. This is
applied to the smaller-rank effect when its physical Born identity holds. -/
theorem complement_bad_eq (a : I→V) (f g : Secret V→ℝ) (ε : ℝ) :
    sourceBad a (fun s=>1-f s) (fun s=>1-g s) ε=sourceBad a f g ε := by
  unfold sourceBad
  have h (s : Secret V) : |1-f s-(1-g s)|=|f s-g s| := by
    rw [show 1-f s-(1-g s)=-(f s-g s) by ring,abs_neg]
  simp_rw [h]
end Ensemble
end
end Nightfall.BinaryCharacterV1
