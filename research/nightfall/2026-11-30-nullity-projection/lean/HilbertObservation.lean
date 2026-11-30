import HilbertRoot

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eval_map {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (P : E→ₗ[ℝ] F) (p : Poly I E) (x : I→ℝ) :
    evaluate (fun S=>P(p S)) x=P(evaluate p x) := by
  simp [evaluate,map_sum,map_smul]

def addConstant (p : Poly I E) (c : E) : Poly I E :=
  fun S=>p S+(if S=∅ then c else 0)

theorem eval_addConstant (p : Poly I E) (c : E) (x : I→ℝ) :
    evaluate (addConstant p c) x=evaluate p x+c := by
  classical
  unfold evaluate addConstant
  simp only [smul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    simp [hS]
  · simp

theorem observation_projected (a : I→V) (p : Poly I E) (d Q r : ℕ)
    (hd : 0<d) (hQ : 0<Q) (hsmall : Q<Fintype.card I) (hr : 0<r)
    (B : ℝ) (hp : Degree d p) (hb : Bounded p B)
    (P : E→ₗ[ℝ] E) (hrank : Module.finrank ℝ (LinearMap.range P)=r)
    (hP : ∀ x,P(P x)=P x) (horth : ∀ x y,inner ℝ (P x) (y-P y)=0)
    (hcontract : ∀ x,‖P x‖≤‖x‖) :
    let μ : E := (Fintype.card (Secret V):ℝ)⁻¹ • ∑ s : Secret V,evaluate p (source a s)
    let τ : ℝ := (∑ s : Secret V,
      ‖(evaluate p (source a s)-P(evaluate p (source a s)))-(μ-P μ)‖^2) /
      (Fintype.card (Secret V):ℝ)
    ∃ J : Finset I,∃ g : Poly I E,
      J.card=Q ∧ (∀ S,¬S⊆J→g S=0) ∧
      sourceRisk a p g≤τ+(K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*Q) := by
  classical
  let F := LinearMap.range P
  have hr' : 0<Module.finrank ℝ F := by change 0<Module.finrank ℝ (LinearMap.range P); omega
  letI : FiniteDimensional ℝ F := Module.finite_of_finrank_pos hr'
  letI : Nontrivial F := Module.nontrivial_of_finrank_pos hr'
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  let pp : Poly I F := fun S=>P.rangeRestrict (p S)
  have hpd : Degree d pp := by intro S hS; simp [pp,hp S hS]
  have hpb : Bounded pp B := by
    intro x hx
    change ‖(evaluate pp x : F).val‖≤B
    have he : (evaluate pp x : F).val=P(evaluate p x) := by
      rw [show evaluate pp x=P.rangeRestrict (evaluate p x) from eval_map P.rangeRestrict p x]
      rfl
    rw [he]
    exact (hcontract _).trans (hb x hx)
  have hroot := hilbert_root_sum (project a d pp) d (W d*B)
    (project_degree a d pp hpd) (hilbert_projection_bound a d pp B hpd hpb) hd
  rw [show Module.finrank ℝ F=r from hrank] at hroot
  let Γ := D d*W d*B/sphereA r
  have hΓ : (∑ i,rootInfluence (project a d pp) i)≤Γ := by simpa [Γ,mul_assoc] using hroot
  obtain ⟨J,hJ,herror⟩ := observation_from_root_budget a pp d Q hpd hQ hsmall Γ hΓ
  let gg := truncate J (project a d pp)
  let μ : E := (Fintype.card (Secret V):ℝ)⁻¹ • ∑ s : Secret V,evaluate p (source a s)
  let g : Poly I E := addConstant (fun S=>(gg S).val) (μ-P μ)
  refine ⟨J,g,hJ,?_,?_⟩
  · intro S hS
    have hn : S≠∅ := fun he=>hS (he ▸ Finset.empty_subset J)
    simp [g,addConstant,gg,truncate,hS,hn]
  · have heval (x : I→ℝ) : evaluate g x=(evaluate gg x).val+(μ-P μ) := by
      rw [show g=addConstant (fun S=>(gg S).val) (μ-P μ) from rfl,eval_addConstant]
      rw [show evaluate (fun S=>(gg S).val) x=(evaluate gg x).val from
        eval_map (LinearMap.range P).subtype gg x]
    have hpp (x : I→ℝ) : (evaluate pp x).val=P(evaluate p x) := by
      rw [show evaluate pp x=P.rangeRestrict (evaluate p x) from eval_map P.rangeRestrict p x]
      rfl
    have hfixed (x : F) : P x.val=x.val := by
      obtain ⟨y,hy⟩ := x.property
      rw [← hy,hP]
    have hid (s : Secret V) :
        ‖evaluate p (source a s)-evaluate g (source a s)‖^2 =
        ‖evaluate pp (source a s)-evaluate gg (source a s)‖^2 +
        ‖(evaluate p (source a s)-P(evaluate p (source a s)))-(μ-P μ)‖^2 := by
      rw [heval]
      have h := orthogonal_residual P hP horth (evaluate p (source a s))
        (evaluate gg (source a s)).val μ (hfixed _)
      rw [← hpp] at h
      exact h
    unfold sourceRisk
    simp_rw [hid,Finset.sum_add_distrib,add_div]
    have hA : sphereA r≠0 := ne_of_gt (sphereA_pos r hr)
    have hQ' : (Q:ℝ)≠0 := by positivity
    have hnum : (K a d:ℝ)*Γ^2/(4*Q)=
        (K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*Q) := by
      dsimp [Γ]
      field_simp
      <;> ring
    rw [hnum] at herror
    unfold sourceRisk at herror
    linarith

theorem hilbert_rank_observation (a : I→V) (d Q r : ℕ) : HilbertRankClaim a d Q r := by
  intro E _ _ p B P hd hQ hsmall hr hp hb hrank hP horth hcontract
  exact observation_projected a p d Q r hd hQ hsmall hr B hp hb P hrank hP horth hcontract

/-- Zero-degree targets have no nonconstant coefficient. -/
theorem degree_zero_constant (p : Poly I E) (hp : Degree 0 p) (x : I→ℝ) :
    evaluate p x=p ∅ := by
  classical
  unfold evaluate
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    simp [hp S hn]
  · simp

/-- The coefficient form of the scalar query-budget ceiling. The real
risk comparison is done before converting back to a natural query count. -/
theorem scalar_at_risk (a : I→V) (p : Poly I ℝ) (d : ℕ) (B η : ℝ)
    (hd : 0<d) (hB : 0<B) (hη : 0<η)
    (hp : Degree d p) (hb : Bounded p B) :
    ∃ J : Finset I, ∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) ⌈(K a d:ℝ)*(D d*W d*B)^2/(4*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧ Degree d g ∧ sourceRisk a p g≤η := by
  classical
  let C := (K a d:ℝ)*(D d*W d*B)^2/4
  have hK : 1≤K a d := by
    have hp0 : primitive a (∅ : Finset I) := (primitive_iff_no_zero a ∅).2 (by simp)
    have hm : (∅ : Finset I)∈fiber a d (0:V) := by simp [fiber,frequency,hp0]
    have hcard := Finset.card_pos.mpr ⟨_,hm⟩
    exact hcard.trans_le (Finset.le_sup (f:=fun v : V=>(fiber a d v).card) (Finset.mem_univ 0))
  have hW : 0<W d := by
    unfold W
    apply Finset.prod_pos
    intro j _
    have hT := cheb_two_ge_one d
    have hh := pow_den_pos (j+1) (Nat.succ_pos _)
    positivity
  have hD : 0<D d := by unfold D; positivity
  have hC : 0<C := by dsimp [C]; positivity
  let Q := ⌈C/η⌉₊
  have hceil : C/η≤(Q:ℝ) := Nat.le_ceil _
  have hQ : 0<Q := by
    have hpos := div_pos hC hη
    by_contra! h
    have hzero : Q=0 := by omega
    rw [hzero,Nat.cast_zero] at hceil
    linarith
  obtain ⟨J,g,hcard,hsupp,hdeg,herr⟩ := scalar_observation a d Q p B hd hQ hp hb
  refine ⟨J,g,?_,hsupp,hdeg,?_⟩
  · simpa [Q,C,div_div_eq_mul_div,mul_comm] using hcard
  · have hq : 0<(Q:ℝ) := by positivity
    have hh := (div_le_iff₀ hη).mp hceil
    apply herr.trans
    apply (div_le_iff₀ (by positivity : 0<4*(Q:ℝ))).2
    dsimp [C] at hh
    linarith

end
end Nightfall.BinaryCharacterV1
