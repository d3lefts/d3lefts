import CausalObservationStage

/-! Degree-stage source candidates. The actual energy drift and the
sharp rare-switch information constant are used. The continuous
small-switch Markov bound and all-degree projected influence bound
must still supply the local dichotomy; they are not asserted as axioms. -/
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

noncomputable def sharpSwitchEta (d v : ℝ) : ℝ := v/(18*d^2)
noncomputable def sharpSwitchWeight (K v : ℝ) : ℝ := v/(18*K)

/-- Exact constants printed in Lemma 4.1, independent of the weaker
Paper VI switching estimates. -/
theorem sharp_switch_constants (K d v : ℝ) (hK : 0 < K) (hd : 0 < d) :
    K*sharpSwitchWeight K v = v/18 ∧
    4*d^2*sharpSwitchEta d v = 2*v/9 ∧
    2*sharpSwitchWeight K v*(sharpSwitchEta d v)^2 = v^3/(2916*K*d^4) := by
  unfold sharpSwitchWeight sharpSwitchEta
  constructor
  · field_simp [hK.ne'] <;> ring
  · constructor <;> field_simp [hK.ne',hd.ne'] <;> ring

/-- A large-switch posterior event supplies the exact factor-two
Pinsker information charge, using the real latent weights. -/
theorem sharp_rare_switch_gain (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (hW : 0 < Vs w)
    (j : ι) (K d v : ℝ) (hK : 0 < K) (hd : 0 < d) (hv : 0 < v)
    (hrare : sharpSwitchWeight K v * Vs w <
      ∑ θ, w θ*(if sharpSwitchEta d v < tvd (P θ j) (qmix P w j) then (1:ℝ) else 0)) :
    v^3/(2916*K*d^4)*Vs w < informationGain P w j := by
  classical
  let η := sharpSwitchEta d v
  let p := sharpSwitchWeight K v
  have hη : 0 < η := by dsimp [η,sharpSwitchEta]; positivity
  have ht : ∀ θ, η^2*(w θ*(if η < tvd (P θ j) (qmix P w j) then (1:ℝ) else 0)) ≤
      w θ*tvd (P θ j) (qmix P w j)^2 := by
    intro θ
    split_ifs with hh
    · simp only [mul_one]
      have hsq := pow_le_pow_left₀ hη.le hh.le 2
      nlinarith only [mul_le_mul_of_nonneg_left hsq (hw θ)]
    · simp
      exact mul_nonneg (hw θ) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := (univ : Finset Θ)) (fun θ _ => ht θ)
  rw [← Finset.mul_sum] at hsum
  have hr : p*Vs w < ∑ θ, w θ*(if η < tvd (P θ j) (qmix P w j) then (1:ℝ) else 0) := hrare
  have hlt := (mul_lt_mul_of_pos_left hr (sq_pos_of_pos hη)).trans_le hsum
  have hp := sharp_posterior_pinsker P hP0 hP1 w hw hW j
  have hc : 2*p*η^2 = v^3/(2916*K*d^4) := (sharp_switch_constants K d v hK hd).2.2
  unfold informationGain
  rw [← hc]
  nlinarith only [hlt,hp]

/-- A genuine stopping phase. The local premise supplies a released
unread coordinate with either an energy charge or an information
charge. The phase constructs a legal physical tree, not a free
latent query, and stops at the specified variance threshold. -/
theorem degree_phase_tree (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (τ a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (S : Posterior ι α Θ → Prop)
    (hpos : ∀ z, S z → ∀ θ, 0 ≤ z.weight θ)
    (hpres : ∀ z j c, S z → j ∈ R \ z.read → S (child P z j c))
    (hgood : ∀ z, S z → τ*mass z < risk P z →
      ∃ j ∈ R \ z.read,
        a*mass z ≤ ∑ θ, z.weight θ*pinfl (P θ) z.target j ∨
        b*mass z ≤ informationGain P z.weight j) :
    ∀ (fuel : ℕ) (s : Posterior ι α Θ), (R \ s.read).card ≤ fuel → S s →
      ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧ exits P τ s t ∧
        expectedReads P s t + frontier P (fun z => energyCost P z/a + entropyCost P z/b) s t ≤
          energyCost P s/a + entropyCost P s/b := by
  classical
  let F : Posterior ι α Θ → ℝ := fun z => energyCost P z/a + entropyCost P z/b
  have hcharge (z : Posterior ι α Θ) (hz : S z) (j : ι) (hj : j ∈ R \ z.read)
      (hg : a*mass z ≤ ∑ θ, z.weight θ*pinfl (P θ) z.target j ∨
          b*mass z ≤ informationGain P z.weight j) :
      mass z + ∑ c, F (child P z j c) ≤ F z := by
    have hE := Phi2_sum P hP1 z.weight z.target j
    have hI := info_chain_total P hP0 hP1 z.read j (mem_sdiff.mp hj).2 z.weight (hpos z hz)
    have hE0 : 0 ≤ ∑ θ, z.weight θ*pinfl (P θ) z.target j :=
      Finset.sum_nonneg fun θ _ => mul_nonneg (hpos z hz θ) (pinfl_nonneg (P θ) (hP0 θ) z.target j)
    have hI0 := informationGain_nonneg P hP0 hP1 z.weight (hpos z hz) j
    dsimp [F,energyCost,entropyCost,child]
    rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,hE]
    have hIs : (∑ c, Info P (insert j z.read) (upd P z.weight j c)) =
      Info P z.read z.weight-informationGain P z.weight j := by linarith only [hI]
    rw [hIs]
    have hEd : 0 ≤ (∑ θ, z.weight θ*pinfl (P θ) z.target j)/a := div_nonneg hE0 ha.le
    have hId : 0 ≤ informationGain P z.weight j/b := div_nonneg hI0 hb.le
    rcases hg with he | hi
    · have hh : mass z ≤ (∑ θ, z.weight θ*pinfl (P θ) z.target j)/a := by
        rw [le_div_iff₀ ha]; simpa only [mul_comm] using he
      rw [sub_div,sub_div]
      linarith only [hh,hId]
    · have hh : mass z ≤ informationGain P z.weight j/b := by
        rw [le_div_iff₀ hb]; simpa only [mul_comm] using hi
      rw [sub_div,sub_div]
      linarith only [hh,hEd]
  intro fuel
  induction fuel with
  | zero =>
      intro s hf hs
      have hgood' : risk P s ≤ τ*mass s := by
        by_contra! hn
        obtain ⟨j,hj,_⟩ := hgood s hs hn
        have hh := card_pos.mpr ⟨j,hj⟩
        omega
      exact ⟨.leaf (mmean P s.weight s.target) false,rfl,True.intro,hgood',by simp [expectedReads,frontier]⟩
  | succ n ih =>
      intro s hf hs
      by_cases hr : risk P s ≤ τ*mass s
      · exact ⟨.leaf (mmean P s.weight s.target) false,rfl,True.intro,hr,by simp [expectedReads,frontier]⟩
      · obtain ⟨j,hj,hg⟩ := hgood s hs (lt_of_not_ge hr)
        have hcard (c : α) : (R \ (child P s j c).read).card ≤ n := by
          change (R \ insert j s.read).card ≤ n
          rw [Finset.sdiff_insert,Finset.card_erase_of_mem hj]
          have hp := card_pos.mpr ⟨j,hj⟩
          omega
        choose trees ht using fun c => ih (child P s j c) (hcard c) (hpres s j c hs hj)
        refine ⟨.node j trees,⟨(mem_sdiff.mp hj).2,fun c => (ht c).1⟩,
          ⟨(mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2,fun c => (ht c).2.1⟩,
          fun c => (ht c).2.2.1,?_⟩
        have hk := Finset.sum_le_sum (s := (univ : Finset α)) (fun c _ => (ht c).2.2.2)
        rw [Finset.sum_add_distrib] at hk
        have hc := hcharge s hs j hj hg
        change mass s + (∑ c, expectedReads P (child P s j c) (trees c)) +
          (∑ c, frontier P F (child P s j c) (trees c)) ≤ F s
        change (∑ c, expectedReads P (child P s j c) (trees c)) +
          (∑ c, frontier P F (child P s j c) (trees c)) ≤ ∑ c, F (child P s j c) at hk
        linarith only [hk,hc]

#print axioms Nightfall.CausalObservation.sharp_switch_constants
#print axioms Nightfall.CausalObservation.sharp_rare_switch_gain
#print axioms Nightfall.CausalObservation.degree_phase_tree
end Nightfall.CausalObservation
