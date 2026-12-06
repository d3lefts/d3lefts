import GSPMinima
import GSPConditional

namespace Nightfall.GSP.AffineInformation

open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Information
open Nightfall.GEv6
open scoped BigOperators

section Uniform
variable {K : Type} [Field K]

noncomputable def uniform (T : Type) [Fintype T] : T → ℝ :=
  fun _ => (Fintype.card T : ℝ)⁻¹

theorem uniform_nonnegative (T : Type) [Fintype T] (x : T) :
    0≤uniform T x := by
  unfold uniform
  positivity

theorem uniform_total (T : Type) [Fintype T] [Nonempty T] :
    ∑ x,uniform T x=1 := by
  have hn : (Fintype.card T : ℝ)≠0 := by positivity
  simp [uniform,Finset.sum_const,nsmul_eq_mul,hn]

theorem uniform_entropy (T : Type) [Fintype T] [Nonempty T] :
    entropy (uniform T)=Real.log (Fintype.card T) := by
  have hpos : 0<(Fintype.card T : ℝ) := by positivity
  unfold entropy uniform
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  unfold Real.negMulLog
  rw [Real.log_inv]
  field_simp [hpos.ne'] <;> ring

/-- Uniform input to a surjective linear map gives a uniform output.
The equality of all fibers is proved by a translation, not assumed. -/
theorem uniform_linear_image {V W : Type}
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W]
    (B : V →ₗ[K] W) (hB : Function.Surjective B) :
    sliceMass B (uniform V)=uniform W := by
  classical
  have hc (u v : W) : sliceMass B (uniform V) u=
      sliceMass B (uniform V) v := by
    obtain ⟨d,hd⟩ := hB (v-u)
    let e : V ≃ V :=
      { toFun := fun x => x+d
        invFun := fun x => x-d
        left_inv := by intro x; change x+d-d=x; simp
        right_inv := by intro x; change x-d+d=x; simp }
    unfold sliceMass
    have he : ∀ x : V,B (e x)=v ↔ B x=u := by
      intro x
      change B (x+d)=v ↔ B x=u
      rw [map_add,hd]
      constructor <;> intro h
      · calc
          B x = (B x+(v-u))-(v-u) := by abel
          _ = u := by rw [h]; abel
      · rw [h]; abel
    have hsum := Equiv.sum_comp e (fun x => if B x=v then uniform V x else 0)
    change (∑ x,if B (e x)=v then uniform V (e x) else 0) =
      ∑ x,if B x=v then uniform V x else 0 at hsum
    simp_rw [he] at hsum
    exact hsum
  funext u
  have ht := slice_mass_total B (uniform V)
  rw [uniform_total] at ht
  have he : (∑ v : W,sliceMass B (uniform V) v)=
      (Fintype.card W : ℝ)*sliceMass B (uniform V) u := by
    rw [Finset.sum_congr rfl (fun v _ => hc v u)]
    simp
  rw [he] at ht
  have hn : (Fintype.card W : ℝ)≠0 := by positivity
  change sliceMass B (uniform V) u = (Fintype.card W:ℝ)⁻¹
  rw [← one_div]
  apply (eq_div_iff hn).2
  simpa [mul_comm] using ht

theorem uniform_product {I : Type} [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,Fintype (X i)] [∀ i,Nonempty (X i)] :
    prodMass (fun i => uniform (X i))=uniform (Plant X) := by
  funext x
  change (∏ i, ((Fintype.card (X i):ℝ)⁻¹)) = (Fintype.card (Plant X):ℝ)⁻¹
  rw [Fintype.card_pi]
  push_cast
  rw [Finset.prod_inv_distrib]

/-- Exact entropy of the uniform image of a genuine dual-row evaluation
in nats. This converts the alphabet cardinality to field-symbol units. -/
theorem uniform_row_entropy {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V] [Fintype K]
    (W : Submodule K (V →ₗ[K] K))
    [Fintype (W →ₗ[K] K)] [DecidableEq (W →ₗ[K] K)] :
    entropy (sliceMass (rowEvalMap W) (uniform V)) =
      (Module.finrank K W : ℝ)*Real.log (Fintype.card K) := by
  rw [uniform_linear_image _ (rowEvalMap_surjective W),uniform_entropy]
  have hc := dual_card (K := K) (Y := W)
  rw [Nat.card_eq_fintype_card] at hc
  rw [hc,Nat.cast_pow,Real.log_pow]

end Uniform

section Network
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
variable [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]

/-- The central label is an actual function of the tuple of local
predictive labels, on the full original Cartesian domain. -/
theorem exists_central_factor {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) :
    ∃ f : ((i : I) → (localRows C M i →ₗ[K] K)) → (predictRows C M →ₗ[K] K),
      ∀ x,f (fun i => rowEvalMap (localRows C M i) (x i)) =
        rowEvalMap (predictRows C M) x := by
  classical
  let r : (i : I) → (localRows C M i →ₗ[K] K) → X i :=
    fun i z => Classical.choose (rowEvalMap_surjective (localRows C M i) z)
  have hr : ∀ i z,rowEvalMap (localRows C M i) (r i z)=z :=
    fun i z => Classical.choose_spec (rowEvalMap_surjective (localRows C M i) z)
  refine ⟨fun z => rowEvalMap (predictRows C M) (fun i => r i (z i)),?_⟩
  intro x
  apply central_label_from_local C M offset
  intro i
  exact hr i _

/-- Proposition 7.1's exact information identity on the actual
predictive spaces, with arbitrary independent local input laws.
The conditional Wyner objective is the genuine finite mixture infimum. -/
theorem predictive_nonuniform_wyner {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)]
    (p : (i : I) → X i → ℝ) (hp : ∀ i x,0≤p i x)
    (hp1 : ∀ i,∑ x,p i x=1) :
    conditionalWyner (rowEvalMap (predictRows C M)) (prodMass p) =
      (∑ i,entropy (sliceMass (rowEvalMap (localRows C M i)) (p i))) -
        entropy (sliceMass (rowEvalMap (predictRows C M)) (prodMass p)) := by
  classical
  obtain ⟨f,hf⟩ := exists_central_factor C M offset
  let z : (i : I) → X i → (localRows C M i →ₗ[K] K) :=
    fun i => rowEvalMap (localRows C M i)
  have hy : (fun x : Plant X => f (fun i => z i (x i))) =
      (rowEvalMap (predictRows C M) : Plant X → _) := funext hf
  have h := independent_label_identity p hp hp1 z f (by
    intro x x' hx hx' hcentral hmove
    rw [hf,hf] at hcentral
    obtain ⟨i,hi⟩ := hmove
    exact funext (local_label_single_move C M offset x x' hcentral i hi))
  rw [hy] at h
  exact h

/-- The rank identity in Theorem 3.7, including nonbinary fields,
proved via actual product mixture lower and upper bounds. Units here
are nats; division by log(q) gives exactly the manuscript field units. -/
theorem predictive_uniform_rank_wyner {A : Type} [Fintype K]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] :
    conditionalWyner (rowEvalMap (predictRows C M)) (uniform (Plant X)) =
      ((∑ i,(Module.finrank K (localRows C M i) : ℝ)) -
        Module.finrank K (predictRows C M))*Real.log (Fintype.card K) := by
  rw [←uniform_product (I := I) (X := X)]
  rw [predictive_nonuniform_wyner C M offset _ (fun i => uniform_nonnegative (X i))
    (fun i => uniform_total (X i)),uniform_product]
  simp_rw [uniform_row_entropy]
  rw [←Finset.sum_mul,sub_mul]

/-- The homomorphic gap splits into the actual optimized common
information plus the independent block closure surplus. -/
theorem hidden_dependence_closure {A : Type} [Fintype K]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] :
    ((∑ i,(Module.finrank K (leastRows C M i) : ℝ)) -
      Module.finrank K (predictRows C M))*Real.log (Fintype.card K) =
    conditionalWyner (rowEvalMap (predictRows C M)) (uniform (Plant X)) +
      (∑ i,((Module.finrank K (leastRows C M i) : ℝ) -
        Module.finrank K (localRows C M i)))*Real.log (Fintype.card K) := by
  rw [predictive_uniform_rank_wyner C M offset,Finset.sum_sub_distrib]
  ring

end Network

end Nightfall.GSP.AffineInformation
