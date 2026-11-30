import CausalObservationPrivate

/-!
Causal Observation: global shared-information accounting on finite,
deterministic, released-coordinate policies. Deadline transitions are not
observations. The existing actual mixture posterior weights and Info
potential are retained even across deadlines. The construction of the
mixed-profile policy and its target-dependent risk bounds is separate.
-/
namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.PaperVI
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture

variable {ι α Θ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]

/-- A policy may advance the public deadline or reveal one original
coordinate. The Boolean tag classifies the information-funded queries. -/
inductive CausalTree (ι α : Type) where
  | stop
  | advance (next : CausalTree ι α)
  | query (j : ι) (information : Bool) (next : α → CausalTree ι α)

def causalLegal (release : ℕ → Finset ι) :
    ℕ → Finset ι → CausalTree ι α → Prop
  | _, _, .stop => True
  | t, B, .advance next => causalLegal release (t+1) B next
  | t, B, .query j _ next =>
      j ∈ release t ∧ j ∉ B ∧ ∀ b, causalLegal release t (insert j B) (next b)

def pathQueries : CausalTree ι α → (ι → α) → ℕ
  | .stop, _ => 0
  | .advance next, x => pathQueries next x
  | .query j _ next, x => 1+pathQueries (next (x j)) x

theorem causal_path_bound (release : ℕ → Finset ι) (t : ℕ)
    (B : Finset ι) (tree : CausalTree ι α)
    (h : causalLegal release t B tree) (x : ι → α) :
    pathQueries tree x + B.card ≤ Fintype.card ι := by
  induction tree generalizing t B with
  | stop =>
      simpa [pathQueries] using Finset.card_le_univ B
  | advance next ih =>
      exact ih (t+1) B h
  | query j tag next ih =>
      obtain ⟨_,hj,hnext⟩ := h
      have hrec := ih (x j) t (insert j B) (hnext (x j))
      rw [Finset.card_insert_of_notMem hj] at hrec
      simp only [pathQueries]
      omega

noncomputable def informationGain
    (P : Θ → ι → α → ℝ) (v : Θ → ℝ) (j : ι) : ℝ :=
  ∑ θ, v θ*kl (P θ j) (qmix P v j)

noncomputable def infoCount (P : Θ → ι → α → ℝ) :
    (Θ → ℝ) → CausalTree ι α → ℝ
  | _, .stop => 0
  | v, .advance next => infoCount P v next
  | v, .query j tag next =>
      (if tag then Vs v else 0) + ∑ b, infoCount P (upd P v j b) (next b)

noncomputable def allGain (P : Θ → ι → α → ℝ) :
    (Θ → ℝ) → CausalTree ι α → ℝ
  | _, .stop => 0
  | v, .advance next => allGain P v next
  | v, .query j _ next =>
      informationGain P v j + ∑ b, allGain P (upd P v j b) (next b)

noncomputable def terminalInfo (P : Θ → ι → α → ℝ) :
    Finset ι → (Θ → ℝ) → CausalTree ι α → ℝ
  | B, v, .stop => Info P B v
  | B, v, .advance next => terminalInfo P B v next
  | B, v, .query j _ next =>
      ∑ b, terminalInfo P (insert j B) (upd P v j b) (next b)

/-- The one-query identity extends to zero mass, which is essential for
a total deterministic tree containing impossible transcripts. -/
theorem info_chain_total (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (B : Finset ι) (j : ι) (hj : j ∉ B)
    (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ) :
    (∑ b, Info P (insert j B) (upd P v j b)) + informationGain P v j = Info P B v := by
  have hV : 0 ≤ Vs v := Finset.sum_nonneg fun θ _ => hv θ
  rcases hV.eq_or_lt with hz | hp
  · have he : v = fun _ => 0 := funext fun θ =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ => hv θ)).mp hz.symm θ (mem_univ θ)
    subst v
    simp [informationGain,upd,info_zero]
  · have h := info_chain P hP0 hP1 B j hj v hv hp
    unfold informationGain
    linarith

theorem informationGain_nonneg (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ) (j : ι) :
    0 ≤ informationGain P v j := by
  have hV : 0 ≤ Vs v := Finset.sum_nonneg fun θ _ => hv θ
  rcases hV.eq_or_lt with hz | hp
  · have he : v = fun _ => 0 := funext fun θ =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ => hv θ)).mp hz.symm θ (mem_univ θ)
    subst v
    simp [informationGain]
  · exact (Finset.sum_nonneg fun θ _ => mul_nonneg (hv θ) (sq_nonneg _)).trans
      (kl_sum_ge P hP0 hP1 v hv hp j)

/-- Exact telescoping of the original-law information, through an
arbitrary number of causally released, history-selected stages. -/
theorem causal_information_telescope (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (release : ℕ → Finset ι) (t : ℕ) (B : Finset ι)
    (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ) (tree : CausalTree ι α)
    (ht : causalLegal release t B tree) :
    terminalInfo P B v tree + allGain P v tree = Info P B v := by
  induction tree generalizing t B v with
  | stop => simp [terminalInfo,allGain]
  | advance next ih => exact ih (t+1) B v hv ht
  | query j tag next ih =>
      obtain ⟨_,hj,hnext⟩ := ht
      have hkids : (∑ b, terminalInfo P (insert j B) (upd P v j b) (next b) +
          allGain P (upd P v j b) (next b)) =
          ∑ b, Info P (insert j B) (upd P v j b) := by
        exact Finset.sum_congr rfl fun b _ =>
          ih b t (insert j B) (upd P v j b)
            (fun θ => mul_nonneg (hv θ) (hP0 θ j b)) (hnext b)
      rw [Finset.sum_add_distrib] at hkids
      have hc := info_chain_total P hP0 hP1 B j hj v hv
      simp only [terminalInfo,allGain]
      linarith

theorem terminal_info_nonneg (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (B : Finset ι) (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ)
    (tree : CausalTree ι α) : 0 ≤ terminalInfo P B v tree := by
  induction tree generalizing B v with
  | stop => exact info_nonneg P hP0 hP1 _ B v rfl hv
  | advance next ih => exact ih B v hv
  | query j tag next ih =>
      exact Finset.sum_nonneg fun b _ => ih b (insert j B) (upd P v j b)
        (fun θ => mul_nonneg (hv θ) (hP0 θ j b))

def charged (P : Θ → ι → α → ℝ) (γ : ℝ) :
    (Θ → ℝ) → CausalTree ι α → Prop
  | _, .stop => True
  | v, .advance next => charged P γ v next
  | v, .query j tag next =>
      (tag = true → γ*Vs v ≤ informationGain P v j) ∧
        ∀ b, charged P γ (upd P v j b) (next b)

theorem information_count_le_gain (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (γ : ℝ) (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ)
    (tree : CausalTree ι α) (hc : charged P γ v tree) :
    γ*infoCount P v tree ≤ allGain P v tree := by
  induction tree generalizing v with
  | stop => simp [infoCount,allGain]
  | advance next ih => exact ih v hv hc
  | query j tag next ih =>
      obtain ⟨htag,hnext⟩ := hc
      have hroot : γ*(if tag then Vs v else 0) ≤ informationGain P v j := by
        cases tag
        · simpa using informationGain_nonneg P hP0 hP1 v hv j
        · simpa using htag rfl
      have hkids : ∑ b, γ*infoCount P (upd P v j b) (next b) ≤
          ∑ b, allGain P (upd P v j b) (next b) :=
        Finset.sum_le_sum fun b _ => ih b (upd P v j b)
          (fun θ => mul_nonneg (hv θ) (hP0 θ j b)) (hnext b)
      simp only [infoCount,allGain,mul_add,Finset.mul_sum]
      exact add_le_add hroot hkids

/-- The information-funded expected count uses one global budget, not a
sum of repeated per-stage common-information charges. -/
theorem single_information_budget (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (release : ℕ → Finset ι) (t : ℕ) (B : Finset ι)
    (γ : ℝ) (hγ : 0 < γ) (v : Θ → ℝ) (hv : ∀ θ, 0 ≤ v θ)
    (tree : CausalTree ι α) (ht : causalLegal release t B tree)
    (hc : charged P γ v tree) :
    infoCount P v tree ≤ Info P B v/γ := by
  have h := causal_information_telescope P hP0 hP1 release t B v hv tree ht
  have hnon := terminal_info_nonneg P hP0 hP1 B v hv tree
  have hcnt := information_count_le_gain P hP0 hP1 γ v hv tree hc
  rw [le_div_iff₀ hγ]
  nlinarith only [h,hnon,hcnt]

/-- Arithmetic for the large-oscillation prepass, with an actual selected
finite coordinate subset rather than a free guard query. -/
theorem large_coordinate_count (D : ι → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hD : ∀ i, 0 ≤ D i)
    (hcap : ∑ i, D i ≤ A) (S : Finset ι)
    (hS : ∀ i ∈ S, 2*τ/A ≤ D i) :
    (S.card : ℝ) ≤ A^2/(2*τ) := by
  have h1 : (S.card : ℝ)*(2*τ/A) ≤ ∑ i ∈ S, D i := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) (fun i hi => hS i hi))
  have h2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => hD i)).trans hcap
  have hh : (S.card : ℝ)*(2*τ/A) ≤ A := h1.trans h2
  rw [mul_div_assoc,div_le_iff₀ hA] at hh
  rw [le_div_iff₀ (show 0 < 2*τ by positivity)]
  nlinarith only [hh]

/-- Capped-tree risk arithmetic; event-wise posterior variance control
and abort probability must be proved on the actual policy separately. -/
theorem capped_risk_bound (τ p β good bad : ℝ)
    (hτ : τ ≤ 1/4) (hp : p ≤ β)
    (hg : good ≤ τ*(1-p)) (hb : bad ≤ p/4) :
    good+bad ≤ τ+(1/4-τ)*β := by
  have h := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hτ)
  nlinarith only [h,hg,hb]

/-- Closed-loop contraction majorant on the real L2 error recurrence. -/
theorem feedback_uniform_bound (ρ c e : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hc : 0 ≤ c) (he : 0 ≤ e) (d : ℕ → ℝ) (h0 : d 0 = 0)
    (hstep : ∀ t, d (t+1) ≤ ρ*d t+c*e) :
    ∀ t, d t ≤ c*e/(1-ρ) := by
  intro t
  induction t with
  | zero => rw [h0]; positivity
  | succ t ih =>
      have h := mul_le_mul_of_nonneg_left ih hρ0
      have hfix : ρ*(c*e/(1-ρ))+c*e = c*e/(1-ρ) := by
        field_simp [show 1-ρ ≠ 0 by linarith] <;> ring
      linarith only [hstep t,h,hfix]

/-- Precision lower-bound arithmetic for the independent-mean witness.
The actual leaf conditional-variance identity remains a distinct unit. -/
theorem independent_mean_count (k m : ℕ) (hk : 0 < k)
    (h : ((k : ℝ)-m)/(4*(k : ℝ)^2) ≤ 1/(8*(k : ℝ))) :
    (k : ℝ)/2 ≤ m := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hh : 0 ≤ ((m : ℝ)-(k : ℝ)/2)*(8*(k : ℝ)) := by nlinarith only [h]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (by positivity))

#print axioms Nightfall.CausalObservation.causal_path_bound
#print axioms Nightfall.CausalObservation.info_chain_total
#print axioms Nightfall.CausalObservation.causal_information_telescope
#print axioms Nightfall.CausalObservation.terminal_info_nonneg
#print axioms Nightfall.CausalObservation.information_count_le_gain
#print axioms Nightfall.CausalObservation.single_information_budget
#print axioms Nightfall.CausalObservation.large_coordinate_count
#print axioms Nightfall.CausalObservation.capped_risk_bound
#print axioms Nightfall.CausalObservation.feedback_uniform_bound
#print axioms Nightfall.CausalObservation.independent_mean_count
end Nightfall.CausalObservation
