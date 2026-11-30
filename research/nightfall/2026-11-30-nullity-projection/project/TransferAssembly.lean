import AmplitudeSimulation

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem W_ge_one (d : ℕ) : 1≤W d := by
  unfold W
  apply Finset.one_le_prod
  intro j _
  have hT := cheb_two_ge_one d
  have hden := pow_den_pos (j+1) (Nat.succ_pos _)
  have h : 0≤2*(Polynomial.Chebyshev.T ℝ d).eval 2/((2:ℝ)^(j+1)-1) := by positivity
  linarith

/-- Pushforward of a finite law by a deterministic function, with exact
expectation identity (including noninjective source parameterizations). -/
def pushLaw {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : Law X) (f : X→Y) : Law Y where
  weight y := ∑ x, if f x=y then μ.weight x else 0
  nonneg y := Finset.sum_nonneg (fun x _=>by split <;> simp [μ.nonneg x])
  mass := by
    rw [Finset.sum_comm]
    simpa using μ.mass

theorem expect_pushLaw {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : Law X) (f : X→Y) (g : Y→ℝ) :
    expect (pushLaw μ f) g=expect μ (g∘f) := by
  classical
  unfold expect pushLaw
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

def characterLaw (a : I→V) : Law (SignAssignment I) :=
  pushLaw (secretLaw V) (fun s=>bits (source a s))

theorem characterLaw_risk (a : I→V) (p g : Poly I ℝ) :
    expect (characterLaw a) (fun x=>(evaluate p (toSigns x)-evaluate g (toSigns x))^2)
      =sourceRisk a p g := by
  unfold characterLaw
  rw [expect_pushLaw,secret_expect]
  simp [Function.comp_def,bits_sign _ (source_sign a _),sourceRisk,average,Real.norm_eq_abs,sq_abs]

/-- Retain the actual estimator and its full-cube norm, rather than merely
an existential risk bound. This is the stronger input needed for Cor. 7.1. -/
theorem bounded_observation_at_budget (a : I→V) (p : Poly I ℝ) (d Q : ℕ)
    (hd : 0<d) (hQ : 0<Q) (hp : Degree d p) (hb : Bounded p 1) :
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) Q ∧
      (∀ S,¬S⊆J→g S=0) ∧ Degree d g ∧ Bounded g (W d) ∧
      sourceRisk a p g≤(K a d:ℝ)*(D d*W d)^2/(4*Q) := by
  classical
  by_cases hsmall : Q<Fintype.card I
  · have hroot := scalar_root_unconditional (project a d p) d (W d*1) hd
        (project_degree a d p hp) (scalar_projection_bound a d p 1 hp hb)
    have hΓ : (∑ i,rootInfluence (project a d p) i)≤D d*W d := by simpa using hroot
    obtain ⟨J,hJ,herr⟩ := observation_from_root_budget a p d Q hp hQ hsmall _ hΓ
    refine ⟨J,truncate J (project a d p),by simp [hJ,min_eq_right hsmall.le],
      fun S hS=>by simp [truncate,hS],truncate_degree J _ d (project_degree a d p hp),?_,herr⟩
    simpa using truncate_bounded J (project a d p) (W d*1)
      (scalar_projection_bound a d p 1 hp hb)
  · refine ⟨univ,p,by simp [min_eq_left (Nat.le_of_not_gt hsmall)],
      fun S hS=>(hS (Finset.subset_univ S)).elim,hp,?_,?_⟩
    · intro x hx
      exact (hb x hx).trans (W_ge_one d)
    · simp [sourceRisk]
      positivity

/-- Corollary 7.1 at the actual original-coordinate ceiling budget. The
same estimator gives all three transfer inequalities, simultaneously. -/
theorem transfer_at_risk (a : I→V) (p : Poly I ℝ) (d : ℕ) (hd : 0<d)
    (hp : Degree d p) (hp01 : ∀ x,SignCube x→evaluate p x∈Set.Icc (0:ℝ) 1)
    (η : ℝ) (hη : 0<η) :
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) ⌈(K a d:ℝ)*(D d*W d)^2/(4*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      ∀ ν : Law (SignAssignment I),
        (∀ Δ, DiscrepancyBound (characterLaw a) ν (2*d) Δ →
          expect ν (fun x=>(evaluate p (toSigns x)-clip01 (evaluate g (toSigns x)))^2)
          ≤η+(1+W d)^2*Δ) ∧
        (expect ν (fun x=>(evaluate p (toSigns x)-clip01 (evaluate g (toSigns x)))^2)
          ≤η+tvPositive (characterLaw a) ν) ∧
        (∀ D0,0≤D0→(∀ x,ν.weight x≤D0*(characterLaw a).weight x) →
          expect ν (fun x=>(evaluate p (toSigns x)-clip01 (evaluate g (toSigns x)))^2)≤D0*η) := by
  classical
  have hb : Bounded p 1 := by
    intro x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hp01 x hx).1]
    exact (hp01 x hx).2
  let C := (K a d:ℝ)*(D d*W d)^2/4
  let Q := ⌈C/η⌉₊
  have hK : 1≤K a d := by
    have hp0 : primitive a (∅ : Finset I) := (primitive_iff_no_zero a ∅).2 (by simp)
    have hm : (∅ : Finset I)∈fiber a d (0:V) := by simp [fiber,frequency,hp0]
    exact (Finset.card_pos.mpr ⟨_,hm⟩).trans_le
      (Finset.le_sup (f:=fun v : V=>(fiber a d v).card) (Finset.mem_univ 0))
  have hD : 0<D d := by unfold D; positivity
  have hW : 0<W d := lt_of_lt_of_le zero_lt_one (W_ge_one d)
  have hC : 0<C := by dsimp [C]; positivity
  have hceil : C/η≤(Q:ℝ) := Nat.le_ceil _
  have hQ : 0<Q := by
    by_contra! h
    have hz : Q=0 := by omega
    rw [hz,Nat.cast_zero] at hceil
    exact (not_lt_of_ge hceil) (by positivity)
  obtain ⟨J,g,hJ,hsupp,hgd,hgb,herr⟩ := bounded_observation_at_budget a p d Q hd hQ hp hb
  have hr : sourceRisk a p g≤η := by
    apply herr.trans
    apply (div_le_iff₀ (by positivity : 0<4*(Q:ℝ))).2
    have hh := (div_le_iff₀ hη).mp hceil
    dsimp [C] at hh
    linarith
  have hμ : expect (characterLaw a) (fun x=>(evaluate p (toSigns x)-evaluate g (toSigns x))^2)≤η := by
    rwa [characterLaw_risk]
  refine ⟨J,g,by simpa [Q,C,div_div_eq_mul_div] using hJ,hsupp,?_⟩
  intro ν
  let f := fun x : SignAssignment I=>evaluate p (toSigns x)
  let h := fun x : SignAssignment I=>evaluate g (toSigns x)
  let loss := fun x=>(f x-clip01 (h x))^2
  have hclip : expect (characterLaw a) loss≤η :=
    (expect_clipped_risk (characterLaw a) f h (fun x=>hp01 _ (toSigns_cube x))).trans hμ
  have hloss (x : SignAssignment I) : loss x∈Set.Icc (0:ℝ) 1 := by
    have hf := hp01 _ (toSigns_cube x)
    have hc0 : 0≤clip01 (h x) := le_max_left _ _
    have hc1 : clip01 (h x)≤1 := max_le (by norm_num) (min_le_left _ _)
    refine ⟨by positivity,?_⟩
    dsimp [loss,f] at *
    nlinarith [mul_nonneg (show 0≤1+(evaluate p (toSigns x)-clip01 (h x)) by linarith)
      (show 0≤1-(evaluate p (toSigns x)-clip01 (h x)) by linarith)]
  refine ⟨?_,?_,?_⟩
  · intro Δ hΔ
    exact fixed_degree_shift (characterLaw a) ν p g d (W d) η Δ hW.le hp hgd hp01 hgb hμ hΔ
  · exact (tv_bounded_loss (characterLaw a) ν loss hloss).trans (by linarith)
  · intro D0 hD0 hdom
    exact dominated_risk (characterLaw a) ν loss D0 η hD0 (fun x=>(hloss x).1) hdom hclip

end
end Nightfall.BinaryCharacterV1
