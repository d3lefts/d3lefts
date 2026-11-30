import CausalObservationPinsker

/-! Source-connected guarded posterior mechanism. All posterior quantities
use the original mixture model and actual coordinate sections. -/
namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.PaperVI
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture

variable {ι α Θ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]

/-- The exact unnormalized posterior variance inequality of Lemma 3.1.
The information term uses the printed sharp coefficient. -/
theorem posterior_envelope_risk (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ)
    (g : (ι → α) → ℝ) (D : ι → ℝ) (hD : Envelope g D) :
    mvar P v g ≤ Vs v*((∑ i, D i^2)/4) +
      (∑ i, D i)/2 * ∑ i, D i*informationGain P v i := by
  classical
  have hV0 : 0 ≤ Vs v := Finset.sum_nonneg fun θ _ => hv θ
  rcases hV0.eq_or_lt with hz | hp
  · have he : v = fun _ => 0 := funext fun θ =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ => hv θ)).mp hz.symm θ (mem_univ θ)
    subst v
    simp [mvar,Ex,Vs,informationGain]
  · let π : Θ → ℝ := fun θ => v θ / Vs v
    have hπ0 : ∀ θ, 0 ≤ π θ := fun θ => div_nonneg (hv θ) hp.le
    have hπ1 : ∑ θ, π θ = 1 := by
      simp only [π,← Finset.sum_div]
      exact div_self hp.ne'
    have hm : mmean P v g = ∑ θ, π θ*pexp (P θ) g := by
      unfold mmean Ex
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun θ _ => by dsimp [π]; ring
    obtain ⟨κ,hκ⟩ := seed_coupling_exists P hP0 hP1 (qmix P v)
      (qmix_nonneg P hP0 v hv) (qmix_sum P hP1 v hp)
    have hprivate := private_variance_cap P hP0 hP1 π hπ0 hπ1 g D hD
    have hlatent := latent_variance_tv P (qmix P v) κ hκ π hπ0 hπ1 g D hD
    rw [← hm] at hlatent
    have hn (L : Θ → ℝ) : (∑ θ, π θ*L θ)*Vs v = ∑ θ, v θ*L θ :=
      weighted_normalize v hp L
    have hprivate' := mul_le_mul_of_nonneg_right hprivate hp.le
    rw [hn] at hprivate'
    have hlatent' := mul_le_mul_of_nonneg_right hlatent hp.le
    rw [hn] at hlatent'
    have he : ((∑ i, D i)*∑ i, D i*(∑ θ, π θ*tvd (P θ i) (qmix P v i)^2))*Vs v =
        (∑ i, D i)*∑ i, D i*(∑ θ, v θ*tvd (P θ i) (qmix P v i)^2) := by
      rw [mul_assoc,Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,hn]
    rw [he] at hlatent'
    have htv : (∑ i, D i*(∑ θ, v θ*tvd (P θ i) (qmix P v i)^2)) ≤
        (∑ i, D i*informationGain P v i)/2 := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      have hh := sharp_posterior_pinsker P hP0 hP1 v hv hp i
      change 2*(∑ θ, v θ*tvd (P θ i) (qmix P v i)^2) ≤ informationGain P v i at hh
      have hhalf : (∑ θ, v θ*tvd (P θ i) (qmix P v i)^2) ≤ informationGain P v i/2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hhalf (hD.1 i)
      linarith only [hmul]
    have hsum0 : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD.1 i
    have hh := mul_le_mul_of_nonneg_left htv hsum0
    rw [mvar_decomp P hP1 v g]
    nlinarith only [hprivate',hlatent',hh]

/-- Light sections have at most half the tolerance in private risk.
The release/read mask is encoded by zero oscillation on forbidden
coordinates. A query is selected from the actual legal set. -/
theorem light_posterior_max_gain (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ)
    (g : (ι → α) → ℝ) (D : ι → ℝ) (hD : Envelope g D)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hcap : ∑ i, D i ≤ A) (hlight : ∀ i, D i ≤ 2*τ/A)
    (S : Finset ι) (hzero : ∀ i, i ∉ S → D i = 0)
    (hrisk : (τ/2)*Vs v < mvar P v g) :
    ∃ j ∈ S, mvar P v g ≤ (τ/2)*Vs v + (A^2/2)*informationGain P v j := by
  classical
  have hr := posterior_envelope_risk P hP0 hP1 v hv g D hD
  have hp := light_private_cap D A τ hA hτ hD.1 hcap hlight
  have hV0 : 0 ≤ Vs v := Finset.sum_nonneg fun θ _ => hv θ
  have hp' := mul_le_mul_of_nonneg_left hp hV0
  have hS : S.Nonempty := by
    by_contra hn
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hd : ∀ i, D i = 0 := fun i => hzero i (by simp [he])
    simp [hd] at hr
    have hh := mul_nonneg (show 0 ≤ τ/2 by positivity) hV0
    linarith
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image (informationGain P v) hS
  have hg0 := informationGain_nonneg P hP0 hP1 v hv j
  have hterm (i : ι) : D i*informationGain P v i ≤ D i*informationGain P v j := by
    by_cases hi : i ∈ S
    · exact mul_le_mul_of_nonneg_left (hmax i hi) (hD.1 i)
    · simp [hzero i hi]
  have hsum : (∑ i, D i*informationGain P v i) ≤ (∑ i, D i)*informationGain P v j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hterm i
  have hD0 : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD.1 i
  have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (∑ i, D i)/2 by positivity)
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hcap 2) hg0
  refine ⟨j,hj,?_⟩
  nlinarith only [hr,hp',hh,hs]

/-- Actual information-funded coordinate when the deadline variance
threshold fails. No latent variable or unobserved guard is queried. -/
theorem light_posterior_information_query (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ)
    (g : (ι → α) → ℝ) (D : ι → ℝ) (hD : Envelope g D)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hcap : ∑ i, D i ≤ A) (hlight : ∀ i, D i ≤ 2*τ/A)
    (S : Finset ι) (hzero : ∀ i, i ∉ S → D i = 0)
    (hrisk : τ*Vs v < mvar P v g) :
    ∃ j ∈ S, (τ/A^2)*Vs v < informationGain P v j := by
  have hV0 : 0 ≤ Vs v := Finset.sum_nonneg fun θ _ => hv θ
  have hhalf : (τ/2)*Vs v < mvar P v g := by
    nlinarith only [hrisk,mul_nonneg hτ.le hV0]
  obtain ⟨j,hj,hg⟩ := light_posterior_max_gain P hP0 hP1 v hv g D hD A τ hA hτ hcap hlight S hzero hhalf
  refine ⟨j,hj,?_⟩
  have hA2 : 0 < A^2 := sq_pos_of_pos hA
  rw [div_mul_eq_mul_div,div_lt_iff₀ hA2]
  nlinarith only [hg,hrisk]

/-- Invariant for a guarded stage after its physical guard and heavy
coordinate queries. All remaining functions are actual posterior sections. -/
def LightState (release : Finset ι) (A τ : ℝ) (s : Posterior ι α Θ) : Prop :=
  (∀ θ, 0 ≤ s.weight θ) ∧ ∃ D : ι → ℝ,
    Envelope s.target D ∧ (∑ i, D i) ≤ A ∧
      (∀ i, D i ≤ 2*τ/A) ∧
      (∀ i, i ∉ release \ s.read → D i = 0)

theorem lightState_pres (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (release : Finset ι)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hs : LightState release A τ s)
    (j : ι) (b : α) :
    LightState release A τ (child P s j b) := by
  classical
  obtain ⟨hv,D,hD,hcap,hlight,hzero⟩ := hs
  let E : ι → ℝ := fun i => if i = j then 0 else D i
  refine ⟨fun θ => mul_nonneg (hv θ) (hP0 θ j b), E,
    envelope_section s.target D hD j b,?_,?_,?_⟩
  · exact (Finset.sum_le_sum fun i _ => by dsimp [E]; split_ifs <;> first | exact hD.1 i | exact le_rfl).trans hcap
  · intro i
    dsimp [E]
    split_ifs
    · positivity
    · exact hlight i
  · intro i hi
    dsimp [E]
    split_ifs with hij
    · rfl
    · apply hzero
      intro hh
      apply hi
      change i ∈ release \ insert j s.read
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hh).1,
        fun hm => (Finset.mem_insert.mp hm).elim hij (Finset.mem_sdiff.mp hh).2⟩

/-- A source-level witness for the deterministic-depth block proof. -/
theorem light_block (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (release : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hs : LightState release A τ s)
    (b : ℕ) (hb : 0 < b) :
    ∃ t : DTree ι α, legal P s t ∧ (∀ x, t.queries x ≤ b) ∧
      frontier P (risk P) s t ≤
        (τ/2)*mass s + ((A^2/2)*entropyCost P s)/b := by
  classical
  let S := LightState (Θ := Θ) (α := α) release A τ
  let F : Posterior ι α Θ → ℝ := fun z => (A^2/2)*entropyCost P z
  let Good : Posterior ι α Θ → ι → Prop := fun z j =>
    j ∈ release \ z.read ∧
      risk P z ≤ (τ/2)*mass z + (A^2/2)*informationGain P z.weight j
  let choose : Posterior ι α Θ → Option ι := fun z =>
    if h : (τ/2)*mass z < risk P z ∧ ∃ j, Good z j then some h.2.choose else none
  have hpres : ∀ z j c, S z → j ∉ z.read → S (child P z j c) :=
    fun z j c hz _ => lightState_pres P hP0 release A τ hA hτ z hz j c
  have hpos : ∀ z, S z → ∀ θ, 0 ≤ z.weight θ := fun z hz => hz.1
  have hgood (z : Posterior ι α Θ) (hz : S z) (hr : (τ/2)*mass z < risk P z) : ∃ j, Good z j := by
    obtain ⟨hv,D,hD,hcap,hlight,hzero⟩ := hz
    exact light_posterior_max_gain P hP0 hP1 z.weight hv z.target D hD A τ hA hτ hcap hlight _ hzero hr
  have hchoose : ∀ z j, S z → choose z = some j → j ∉ z.read := by
    intro z j hz hj
    by_cases h : (τ/2)*mass z < risk P z ∧ ∃ j, Good z j
    · have he : h.2.choose = j := by simpa only [choose,dif_pos h,Option.some.injEq] using hj
      rw [← he]
      exact (Finset.mem_sdiff.mp h.2.choose_spec.1).2
    · simp [choose,h] at hj
  have hF0 : ∀ z, S z → 0 ≤ F z := by
    intro z hz
    exact mul_nonneg (by positivity) (info_nonneg P hP0 hP1 _ z.read z.weight rfl hz.1)
  have hcharge : ∀ z, S z → risk P z +
      (match choose z with | none => F z | some j => ∑ c, F (child P z j c)) ≤
        (τ/2)*mass z + F z := by
    intro z hz
    by_cases h : (τ/2)*mass z < risk P z ∧ ∃ j, Good z j
    · simp only [choose,dif_pos h]
      have hj := h.2.choose_spec
      have hc := info_chain_total P hP0 hP1 z.read h.2.choose
        (Finset.mem_sdiff.mp hj.1).2 z.weight hz.1
      have he : (∑ c, F (child P z h.2.choose c)) =
          (A^2/2)*(Info P z.read z.weight-informationGain P z.weight h.2.choose) := by
        dsimp [F,entropyCost,child]
        rw [← Finset.mul_sum]
        congr 1
        linarith
      rw [he]
      change risk P z + A^2/2*(Info P z.read z.weight-informationGain P z.weight h.2.choose)
        ≤ τ/2*mass z + A^2/2*Info P z.read z.weight
      have hh := hj.2
      linarith only [hh]
    · simp only [choose,dif_neg h]
      have hr : risk P z ≤ (τ/2)*mass z := by
        by_contra! hr
        exact h ⟨hr,hgood z hz hr⟩
      linarith
  let t0 : DTree ι α := .leaf (mmean P s.weight s.target) false
  have ht0 : legal P s t0 := rfl
  obtain ⟨t,ht,hq,_,hr⟩ :=
    risk_block_budget P hP0 hP1 S hpres hpos choose hchoose F (fun _ => 0)
      hF0 (τ/2) hcharge (by intro z hz; cases choose z <;> simp)
      s t0 hs ht0 b hb
  exact ⟨t,ht,fun x => by simpa [t0,DTree.queries] using hq x,by simpa [t0,frontier,F] using hr⟩

#print axioms Nightfall.CausalObservation.posterior_envelope_risk
#print axioms Nightfall.CausalObservation.light_posterior_max_gain
#print axioms Nightfall.CausalObservation.light_posterior_information_query
#print axioms Nightfall.CausalObservation.lightState_pres
#print axioms Nightfall.CausalObservation.light_block
end Nightfall.CausalObservation
