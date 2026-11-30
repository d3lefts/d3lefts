import PhysicalQuantum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
open Nightfall.AllOrder.Quantum
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- Reduce a coherent query path to its odd-multiplicity original labels. -/
theorem path_support {J : Type*} [DecidableEq J] (b : J → Option I) (S : Finset J) :
    ∃ R : Finset I, R.card≤S.card ∧
      ∀ x, SignCube x → (∏ j∈S,oracleSigns x (b j))=cubeMonomial R x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [cubeMonomial]⟩
  | @insert j S hj ih =>
    obtain ⟨R,hR,he⟩ := ih
    cases hb : b j with
    | none =>
      refine ⟨R,by simp [hj]; omega,?_⟩
      intro x hx
      rw [Finset.prod_insert hj,hb,oracleSigns,one_mul,he x hx]
    | some i =>
      refine ⟨supportXor {i} R,?_,?_⟩
      · have hh := supportXor_card ({i}:Finset I) R
        simp [hj] at hh ⊢
        omega
      · intro x hx
        rw [Finset.prod_insert hj,hb,oracleSigns,he x hx,←cubeMonomial_mul _ _ x hx]
        simp [cubeMonomial]

section Amplitude
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F

theorem physical_amplitude_poly (P : Option I→E→ₗ[ℂ]E)
    (U : ℕ→E→ₗ[ℂ]E) (ψ : E) (A : E→ₗ[ℂ]F) (T : ℕ)
    (hP : ∀ x a b,a≠b→inner ℂ (P a x) (P b x)=0)
    (hsum : ∀ x,∑ a,P a x=x) (hU : ∀ k x,‖U k x‖≤‖x‖)
    (hψ : ‖ψ‖≤1) (hA : ∀ x,‖A x‖≤‖x‖) :
    ∃ p : Poly I F, Degree T p ∧ Bounded p 1 ∧
      ∀ x,SignCube x→evaluate p x=A (finalState P U ψ T x) := by
  classical
  choose R hR he using fun b : Fin T→Option I=>path_support b (univ:Finset (Fin T))
  let p : Poly I F := fun S=>∑ b : Fin T→Option I,
    if R b=S then A (path P U ψ T b) else 0
  have hp : Degree T p := by
    intro S hS
    apply Finset.sum_eq_zero
    intro b _
    have hb : (R b).card≤T := by simpa using hR b
    have hn : R b≠S := fun h=>by rw [h] at hb; omega
    simp [p,hn]
  have hv (x : I→ℝ) (hx : SignCube x) : evaluate p x=A (finalState P U ψ T x) := by
    calc
      _ = ∑ b : Fin T→Option I,∑ S : Finset I,
          (cubeMonomial S x) • (if R b=S then A (path P U ψ T b) else 0) := by
        unfold evaluate p cubeMonomial
        simp_rw [Finset.smul_sum]
        exact Finset.sum_comm
      _ = ∑ b : Fin T→Option I,(cubeMonomial (R b) x) • A (path P U ψ T b) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_eq_single (R b)]
        · simp
        · intro S _ hS
          simp [Ne.symm hS]
        · simp
      _ = A (finalState P U ψ T x) := by
        rw [finalState,run_path_expansion,map_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [←he b x hx,map_smul]
        rfl
  refine ⟨p,hp,?_,hv⟩
  intro x hx
  rw [hv x hx]
  apply (hA _).trans
  apply (run_contract P U ψ hP hsum hU T (fun _=>oracleSigns x) ?_).trans hψ
  intro j a
  cases a with
  | none => simp [oracleSigns]
  | some i => rcases hx i with h|h <;> simp [oracleSigns,h]
end Amplitude

section FiniteOutput
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-- The degree-T amplitude observation with exact ceiling and all-read fallback. -/
theorem amplitude_at_risk (a : I→V) (p : Poly I F) (d : ℕ)
    (hd : 0<d) (hp : Degree d p) (hb : Bounded p 1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I,∃ g : Poly I F,
      J.card≤min (Fintype.card I)
        ⌈(K a d:ℝ)*(D d*W d)^2/((sphereA (Module.finrank ℝ F))^2*(ε^2*δ))⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>‖evaluate p (source a s)‖^2)
        (fun s=>min 1 (‖evaluate g (source a s)‖^2)) ε≤δ := by
  classical
  let r := Module.finrank ℝ F
  let Γ := D d*W d/sphereA r
  let C := (K a d:ℝ)*Γ^2
  let Q := ⌈C/(ε^2*δ)⌉₊
  have hr : 0<r := Module.finrank_pos
  have ha : 0<sphereA r := sphereA_pos r hr
  have hK : 1≤K a d := by
    have hp0 : primitive a (∅ : Finset I) := (primitive_iff_no_zero a ∅).2 (by simp)
    have hm : (∅ : Finset I)∈fiber a d (0:V) := by simp [fiber,frequency,hp0]
    exact (Finset.card_pos.mpr ⟨_,hm⟩).trans_le
      (Finset.le_sup (f:=fun v : V=>(fiber a d v).card) (Finset.mem_univ 0))
  have hW : 0<W d := by
    unfold W
    apply Finset.prod_pos
    intro j _
    have hT := cheb_two_ge_one d
    have hh := pow_den_pos (j+1) (Nat.succ_pos _)
    positivity
  have hD : 0<D d := by unfold D; positivity
  have hC : 0<C := by dsimp [C,Γ]; positivity
  have hceil : C/(ε^2*δ)≤(Q:ℝ) := Nat.le_ceil _
  have hQ : 0<Q := by
    by_contra! h
    have hzero : Q=0 := by omega
    rw [hzero,Nat.cast_zero] at hceil
    exact (not_lt_of_ge hceil) (by positivity)
  have hQeq : Q=⌈(K a d:ℝ)*(D d*W d)^2/
      ((sphereA r)^2*(ε^2*δ))⌉₊ := by
    dsimp [Q,C,Γ]
    congr 1
    field_simp
    <;> ring
  have hex : ∃ J : Finset I,∃ g : Poly I F,
      J.card≤min (Fintype.card I) Q ∧
      (∀ S,¬S⊆J→g S=0) ∧ sourceRisk a p g≤ε^2*δ/4 := by
    by_cases hsmall : Q<Fintype.card I
    · have hroot := hilbert_root_sum (project a d p) d (W d*1)
        (project_degree a d p hp) (hilbert_projection_bound a d p 1 hp hb) hd
      have hΓ : (∑ i,rootInfluence (project a d p) i)≤Γ := by
        simpa [Γ,r] using hroot
      obtain ⟨J,hJ,herr⟩ := observation_from_root_budget a p d Q hp hQ hsmall Γ hΓ
      refine ⟨J,truncate J (project a d p),by simp [hJ,min_eq_right hsmall.le],
        fun S hS=>by simp [truncate,hS],?_⟩
      apply herr.trans
      apply (div_le_iff₀ (by positivity : 0<4*(Q:ℝ))).2
      have hh := (div_le_iff₀ (by positivity : 0<ε^2*δ)).mp hceil
      dsimp [C] at hh
      nlinarith only [hh]
    · refine ⟨univ,p,by simp [min_eq_left (Nat.le_of_not_gt hsmall)],?_,?_⟩
      · intro S hS
        exact (hS (Finset.subset_univ S)).elim
      · simp [sourceRisk]
        positivity
  obtain ⟨J,g,hJ,hsupp,hrisk⟩ := hex
  refine ⟨J,g,by rwa [←hQeq],hsupp,?_⟩
  apply secret_markov a _ _ ε δ hε
  have hh := expect_mono (secretLaw V)
    (fun s=>(‖evaluate p (source a s)‖^2-min 1 (‖evaluate g (source a s)‖^2))^2)
    (fun s=>4*‖evaluate p (source a s)-evaluate g (source a s)‖^2)
    (fun s=>amplitude_clip_squared _ _ (hb _ (source_sign a s)))
  rw [expect_smul,secret_expect,secret_expect] at hh
  have hh' : average (fun s=>‖evaluate p (source a s)-evaluate g (source a s)‖^2)
      ≤ε^2*δ/4 := hrisk
  linarith

end FiniteOutput

section Effect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The actual positive effect and its square root have the same rank,
via the quotient by their common kernel. -/
theorem effect_sqrt_rank (A M : E→L[ℂ]E)
    (h : LinearMap.ker A.toLinearMap=LinearMap.ker M.toLinearMap) :
    Module.finrank ℂ (LinearMap.range A.toLinearMap)=
      Module.finrank ℂ (LinearMap.range M.toLinearMap) := by
  rw [← A.toLinearMap.quotKerEquivRange.finrank_eq,
    ← M.toLinearMap.quotKerEquivRange.finrank_eq,h]

/-- Pure-state degree-halved simulation for a positive finite-rank effect.
The codomain is the actual square-root range, not the full workspace. -/
theorem physical_finite_rank_simulation (a : I→V)
    (P : Option I→E→ₗ[ℂ]E) (U : ℕ→E→ₗ[ℂ]E) (ψ : E)
    (M : E→L[ℂ]E) (T m : ℕ) (hT : 0<T) (hm : 0<m)
    (hrank : Module.finrank ℂ (LinearMap.range M.toLinearMap)=m)
    (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ x a b,a≠b→inner ℂ (P a x) (P b x)=0)
    (hsum : ∀ x,∑ a,P a x=x) (hU : ∀ k x,‖U k x‖≤‖x‖)
    (hψ : ‖ψ‖≤1) (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ (F : Type _) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (J : Finset I) (g : Poly I F),
      J.card≤min (Fintype.card I)
        ⌈(K a T:ℝ)*(D T*W T)^2/((sphereA (2*m))^2*(ε^2*δ))⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>acceptance P U ψ M.toLinearMap T (source a s))
        (fun s=>min 1 (‖evaluate g (source a s)‖^2)) ε≤δ := by
  obtain ⟨A,hborn,hA,hker⟩ := effect_square_root M hM h1
  let F := LinearMap.range A.toLinearMap
  letI : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  have hc : Module.finrank ℂ F=m := (effect_sqrt_rank A M hker).trans hrank
  have hr : Module.finrank ℝ F=2*m := by rw [finrank_real_of_complex,hc]
  have hrp : 0<Module.finrank ℝ F := by omega
  letI : FiniteDimensional ℝ F := Module.finite_of_finrank_pos hrp
  letI : Nontrivial F := Module.nontrivial_of_finrank_pos hrp
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  obtain ⟨p,hpd,hpb,hpe⟩ := physical_amplitude_poly P U ψ
    A.toLinearMap.rangeRestrict T hP hsum hU hψ (fun x=>hA x)
  obtain ⟨J,g,hJ,hsupp,herr⟩ := amplitude_at_risk a p T hT hpd hpb ε δ hε hδ
  refine ⟨F,inferInstance,inferInstance,J,g,by simpa [hr] using hJ,hsupp,?_⟩
  have he (s : Secret V) : ‖evaluate p (source a s)‖^2 =
      acceptance P U ψ M.toLinearMap T (source a s) := by
    rw [hpe _ (source_sign a s)]
    exact hborn _
  simpa only [he] using herr
end Effect
end
end Nightfall.BinaryCharacterV1
