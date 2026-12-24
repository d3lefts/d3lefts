import CMS6
import DRP12

/-! # The traffic calculus: proofs -/

open MeasureTheory Set Filter Topology

namespace Nightfall.Monograph

open Nightfall.Realization

theorem jpos_abs (j : ℝ) : max j 0 = (|j| + j) / 2 := by
  rcases le_total j 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

section Fibre
variable {C : Type} {J F : C → C → ℝ}

theorem adm_pos (hJ : ∀ c d, J c d = -J d c) (h : Admissible J F) (c d : C) :
    F c d = jpos J c d + min (F c d) (F d c) - if c = d then F c d else 0 := by
  by_cases hcd : c = d
  · subst hcd
    have : J c c = 0 := by have := hJ c c; linarith
    simp [jpos, posPart', this, h.2.1]
  · rw [if_neg hcd, sub_zero]
    have h1 := h.2.2 c d hcd
    show _ = max (J c d) 0 + _
    rcases le_total (F c d) (F d c) with h2 | h2
    · rw [min_eq_left h2, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h2, max_eq_left (by linarith)]; linarith

theorem adm_pos' (hJ : ∀ c d, J c d = -J d c) (h : Admissible J F) (c d : C) :
    F c d = jpos J c d + min (F c d) (F d c) := by
  have h1 := adm_pos hJ h c d
  split_ifs at h1 with hcd
  · subst hcd; rw [h.2.1] at h1 ⊢; simpa using h1
  · linarith

theorem adm_sum [Fintype C] [DecidableEq C] (hJ : ∀ c d, J c d = -J d c) (h : Admissible J F) :
    ∑ c, ∑ d, F c d = 1 / 2 * ∑ c, ∑ d, |J c d| + ∑ c, ∑ d, min (F c d) (F d c) := by
  rw [← (proof_5_6 C J hJ F).2.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => adm_pos' hJ h c d

end Fibre

theorem proof_6_1 : claim_6_1 := by
  constructor
  · intro C _ _ J hJ
    have hJd : ∀ c, J c c = 0 := fun c => by have := hJ c c; linarith
    have hS : ∀ F, Admissible J F → ∀ c d, 0 ≤ min (F c d) (F d c) := fun F h c d =>
      le_min (h.1 c d) (h.1 d c)
    refine ⟨fun F => ⟨fun h => ⟨fun c d => min (F c d) (F d c), fun c d => min_comm _ _, hS F h,
      fun c => by simp [h.2.1], adm_pos' hJ h⟩, ?_⟩, fun F h => ?_⟩
    · rintro ⟨S, h1, h2, h3, h4⟩
      have hp := pos_admissible hJ
      refine ⟨fun c d => ?_, fun c => ?_, fun c d hcd => ?_⟩
      · rw [h4]; exact add_nonneg (hp.1 c d) (h2 c d)
      · rw [h4, h3, add_zero]; exact hp.2.1 c
      · rw [h4, h4, h1 d c]
        have := hp.2.2 c d hcd
        show jpos J c d + S c d - (jpos J d c + S c d) = _
        linarith
    · have hle : ∀ c d, jpos J c d ≤ F c d := admissible_ge hJ h
      have hmin0 : (∀ c d, min (F c d) (F d c) = 0) → F = jpos J := by
        intro h0; funext c d; rw [adm_pos' hJ h c d, h0, add_zero]
      have hppos : ∀ c d, min (jpos J c d) (jpos J d c) = 0 := by
        intro c d
        show min (max (J c d) 0) (max (J d c) 0) = 0
        rw [hJ d c]
        rcases le_total (J c d) 0 with h | h
        · rw [max_eq_right h]; exact min_eq_left (le_max_right _ _)
        · rw [max_eq_right (by linarith : -J c d ≤ 0)]; exact min_eq_right (le_max_right _ _)
      refine ⟨?_, hle, adm_sum hJ h, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro S h1 h2 h3 c d hcd
        have := adm_pos' hJ h c d
        rw [h3 c d] at this ⊢
        have h5 := h3 c d
        rw [← h3 c d] at this
        have h6 := adm_pos' hJ h c d
        rw [← h3 c d]
        linarith
      · rintro rfl c d _ ⟨h1, h2⟩
        have := hppos c d
        have := lt_min h1 h2
        linarith
      · intro h1
        refine hmin0 fun c d => ?_
        by_cases hcd : c = d
        · subst hcd; simp [h.2.1]
        · by_contra hne
          have hpos := lt_of_le_of_ne (hS F h c d) (Ne.symm hne)
          exact h1 c d hcd ⟨hpos.trans_le (min_le_left _ _), hpos.trans_le (min_le_right _ _)⟩
      · rintro rfl; exact ((proof_5_6 C J hJ _).2.1.2 rfl).2
      · intro h1; exact (proof_5_6 C J hJ F).2.1.1 ⟨h, h1⟩
      · rintro rfl G hG; exact admissible_ge hJ hG
      · intro h1; funext c d
        exact le_antisymm (h1 _ (pos_admissible hJ) c d) (hle c d)
      · rintro rfl G G' hG hG' hGG
        have key : ∀ G G' : C → C → ℝ, (∀ c d, 0 ≤ G c d ∧ G c d ≤ jpos J c d) →
            (∀ c d, 0 ≤ G' c d ∧ G' c d ≤ jpos J c d) →
            (∀ c d, G c d - G d c = G' c d - G' d c) → ∀ c d, G c d = G' c d := by
          intro G G' hG hG' hGG c d
          have a1 := hG c d; have a2 := hG' c d; have a3 := hG d c; have a4 := hG' d c
          have a5 := hGG c d
          have a6 := hppos c d
          rcases min_choice (jpos J c d) (jpos J d c) with h6 | h6
          · rw [h6] at a6; linarith
          · rw [h6] at a6; linarith
        funext c d; exact key G G' hG hG' hGG c d
      · intro h1
        have h2 := h1 (fun c d => min (F c d) (F d c)) (fun _ _ => 0)
          (fun c d => ⟨hS F h c d, min_le_left _ _⟩) (fun c d => ⟨le_rfl, h.1 c d⟩)
          (fun c d => by show min (F c d) (F d c) - min (F d c) (F c d) = 0 - 0
                         rw [min_comm]; ring)
        exact hmin0 fun c d => congrFun (congrFun h2 c) d
  · intro s hs
    refine ⟨fun c d => ?_, fun c => if_pos rfl, fun c d hcd => ?_⟩
    · show (0:ℝ) ≤ if c = d then 0 else s
      split_ifs <;> simp [hs]
    · show (if c = d then (0:ℝ) else s) - (if d = c then 0 else s) = 0
      rw [if_neg hcd, if_neg (Ne.symm hcd), sub_self]

theorem sum_erase_split {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B] (η : A → B)
    (f : A → A → ℝ) : ∑ a, ∑ b ∈ Finset.univ.erase a, f a b =
      ∑ a, ∑ b ∈ (Finset.univ.erase a).filter (fun b => η a = η b), f a b +
        ∑ a, ∑ b ∈ Finset.univ.filter (fun b => η a ≠ η b), f a b := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase a) (fun b => η a = η b)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun h => h.2, fun h => ⟨fun e => h (by rw [e]), h⟩⟩

theorem agg_offdiag {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (η : A → B)
    (f : A → A → ℝ) : ∑ x, ∑ y ∈ Finset.univ.erase x, agg η f x y =
      ∑ a, ∑ b ∈ Finset.univ.filter (fun b => η a ≠ η b), f a b := by
  classical
  have h1 : ∀ x, ∑ y ∈ Finset.univ.erase x, agg η f x y =
      ∑ y, if x = y then 0 else agg η f x y := by
    intro x
    rw [← Finset.sum_erase (f := fun y => if x = y then 0 else agg η f x y) Finset.univ
      (a := x) (if_pos rfl)]
    exact Finset.sum_congr rfl fun y hy => by rw [if_neg (Finset.ne_of_mem_erase hy).symm]
  simp only [h1, Finset.sum_filter]
  have h2 : ∀ x y, (if x = y then 0 else agg η f x y) =
      ∑ a, ∑ b, if η a = x then (if η b = y then (if η a ≠ η b then f a b else 0) else 0) else 0 := by
    intro x y
    split_ifs with hxy
    · subst hxy
      symm
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with e1 e2 e3
      · exact absurd (e1.trans e2.symm) e3
      all_goals rfl
    · unfold agg
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases e1 : η a = x <;> by_cases e2 : η b = y <;> simp [e1, e2, hxy]
  simp only [h2]
  calc _ = ∑ a, ∑ b, ∑ x, ∑ y, (if η a = x then (if η b = y then
          (if η a ≠ η b then f a b else 0) else 0) else 0) := by
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single (η a)]
        · rw [Finset.sum_eq_single (η b)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · simp
        · intro x _ hx; simp [Ne.symm hx]
        · simp

theorem proof_8_1 : claim_8_1 := by
  intro C A B _ _ _ _ _ π η J hJ
  have hd := fun a b (h : a ≠ b) => (proof_8_8 C A π J hJ a b h).1
  have h2 : intensity (agg π J) - intensity (agg (η ∘ π) J) =
      1 / 2 * ∑ a, ∑ b ∈ (Finset.univ.erase a).filter (fun b => η a = η b), |agg π J a b| +
        ∑ x, ∑ y ∈ Finset.univ.erase x, Gam η (agg π J) x y := by
    unfold intensity
    rw [sum_erase_split η, ← agg_offdiag η (fun a b => |agg π J a b|)]
    have e : ∀ x y, agg (η ∘ π) J x y = agg η (agg π J) x y := fun x y => agg_comp π η J x y
    simp only [e, Gam]
    have e2 : ∑ x, ∑ y ∈ Finset.univ.erase x, (agg η (fun c d => |agg π J c d|) x y -
        |agg η (agg π J) x y|) / 2 = 1 / 2 * (∑ x, ∑ y ∈ Finset.univ.erase x,
          agg η (fun c d => |agg π J c d|) x y - ∑ x, ∑ y ∈ Finset.univ.erase x,
          |agg η (agg π J) x y|) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e2]; ring
  refine ⟨fun a b hab => ⟨agg_pos π J a b, rfl, gam_symm π hJ a b, gam_nonneg π J a b, hd a b hab⟩,
    h2, ?_⟩
  have h3 : 0 ≤ 1 / 2 * ∑ a, ∑ b ∈ (Finset.univ.erase a).filter (fun b => η a = η b),
      |agg π J a b| := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h4 : 0 ≤ ∑ x, ∑ y ∈ Finset.univ.erase x, Gam η (agg π J) x y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gam_nonneg _ _ _ _
  linarith

theorem proof_8_2 : claim_8_2 := by
  intro C A B _ _ π η J S hJ hS h0 F S'
  have hF : ∀ a b, agg π F a b = max (agg π J a b) 0 + S' a b := by
    intro a b
    show agg π (fun c d => posPart' J c d + S c d) a b = _
    rw [agg_add, agg_pos]; ring
  have hs : ∀ a b, S' a b = S' b a := by
    intro a b
    have h1 : agg π S a b = agg π S b a := by
      rw [agg_swap π S a b]; congr 1; funext c d; exact hS c d
    show agg π S a b + Gam π J a b = agg π S b a + Gam π J b a
    rw [h1, gam_symm π hJ a b]
  have hSn : ∀ a b, 0 ≤ agg π S a b := agg_nonneg π h0
  refine ⟨fun a b hab => ⟨hF a b, hs a b, add_nonneg (hSn a b) (gam_nonneg π J a b), ?_, ?_⟩,
    fun x y _ => gam_comp π η J x y⟩
  · rw [hF, hF, hs b a, agg_antisymm π hJ b a]
    rcases le_total (agg π J a b) 0 with h | h
    · rw [max_eq_right h, zero_add]
      exact min_eq_left (le_add_of_nonneg_left (le_max_right _ _))
    · rw [max_eq_right (by linarith : -agg π J a b ≤ 0), zero_add]
      exact min_eq_right (le_add_of_nonneg_left (le_max_right _ _))
  · rw [hF, ← (proof_8_8 C A π J hJ a b hab).1]
    have h1 := hSn a b
    have h2 := gam_nonneg π J a b
    constructor
    · intro h
      have : agg π S a b + Gam π J a b = 0 := by
        have h' : max (agg π J a b) 0 + (agg π S a b + Gam π J a b) = max (agg π J a b) 0 := h
        linarith
      constructor <;> linarith
    · rintro ⟨h3, h4⟩
      show _ + (agg π S a b + Gam π J a b) = _
      rw [h3, h4]; ring

theorem fal_eq (α j : ℝ) : fal α j = ((1 + 2 * α) * |j| + j) / 2 := by
  rw [fal, jpos_abs]; ring

theorem proof_10_2 : claim_10_2 := by
  have hrule : ∀ α, 0 ≤ α → EdgeRule (fal α) := by
    intro α hα
    refine ⟨fun j => add_nonneg (le_max_right _ _) (mul_nonneg hα (abs_nonneg _)),
      fun l j hl => ?_, fun j => ?_⟩
    · rw [fal_eq, fal_eq, abs_mul, abs_of_nonneg hl]; ring
    · rw [fal_eq, fal_eq, abs_neg]; ring
  have h1 : ∀ α, fal α (-1) = α := by intro α; rw [fal_eq]; norm_num
  refine ⟨fun f => ⟨fun h => ⟨f (-1), h.1 _, ?_⟩, ?_⟩, fun α β h => ?_, fun α hα => ⟨?_, ?_, ?_⟩⟩
  · funext j
    have a1 := h.2.2 1
    rcases le_total 0 j with hj | hj
    · have := h.2.1 j 1 hj
      rw [mul_one] at this
      rw [this, fal_eq, abs_of_nonneg hj]
      have : f 1 = 1 + f (-1) := by linarith
      rw [this]; ring
    · have := h.2.1 (-j) (-1) (by linarith)
      rw [neg_mul_neg, mul_one] at this
      rw [this, fal_eq, abs_of_nonpos hj]; ring
  · rintro ⟨α, hα, rfl⟩; exact hrule α hα
  · rw [← h1 α, ← h1 β, h]
  · rw [fal_eq]; simp
  · intro C _ J hJ
    have hJd : ∀ c, J c c = 0 := fun c => by have := hJ c c; linarith
    have hr := hrule α hα
    refine ⟨⟨fun c d => hr.1 _, fun c => ?_, fun c d _ => ?_⟩, fun c d => by rw [hJ d c],
      fun σ c d => rfl, ?_⟩
    · show fal α (J c c) = 0
      rw [hJd, fal_eq]; simp
    · show fal α (J c d) - fal α (J d c) = _
      rw [hJ d c]; exact hr.2.2 _
    · have h0 : ∑ c, ∑ d, J c d = 0 := by
        have h1 : ∑ c, ∑ d, J c d = -∑ c, ∑ d, J c d := by
          conv_lhs => rw [Finset.sum_comm]
          simp only [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hJ d c
        linarith
      have h1 : ∀ j, fal α j = (1 + 2 * α) * (1 / 2) * |j| + 1 / 2 * j := by
        intro j; rw [fal_eq]; ring
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h0]; ring
  · constructor
    · intro h
      have := h 1
      rw [h1, fal_eq] at this
      norm_num at this
      rcases this with h2 | h2
      · linarith
      · exact h2
    · rintro rfl j
      rw [fal_eq, fal_eq, abs_neg]
      rcases le_total j 0 with h | h
      · rw [abs_of_nonpos h]; ring
      · rw [abs_of_nonneg h]; ring

/-- A label function with no traffic between its different values is constant along paths. -/
theorem sector_persist {𝒞 H Ω 𝓛 : Type} [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [MeasurableSpace Ω] (M : Model 𝒞 H Ω)
    (ℓ : 𝒞 → 𝓛) (h0 : ∀ t ∈ Icc 0 M.T, ∀ c d, ℓ c ≠ ℓ d → M.F c d t = 0) :
    ∀ᵐ ω ∂M.μ, ∀ t ∈ Icc 0 M.T, ℓ (M.X t ω) = ℓ (M.X 0 ω) := by
  classical
  haveI := M.prob
  let Sec : 𝒞 → Finset 𝒞 := fun c => Finset.univ.filter fun d => ℓ d = ℓ c
  have hSec : ∀ c d, d ∈ Sec c ↔ ℓ d = ℓ c := fun c d => by simp [Sec]
  have h0T : (0:ℝ) ≤ M.T := M.coh.time.le
  have hz : ∀ c, M.μ ({ω | M.X 0 ω ∈ Sec c} ∩ {ω | ∃ s ∈ Icc 0 M.T, M.X s ω ∉ Sec c}) = 0 := by
    intro c
    have h1 := M.jump.exit_le (fun a b _ => M.q_nonneg a b) (Sec c) (t := M.T) ⟨h0T, le_rfl⟩
    have h2 : ∫ r in (0:ℝ)..M.T, cross M.q M.μ M.X (Sec c) r = ∫ _r in (0:ℝ)..M.T, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le h0T] at hr
      refine (M.cross_eq (Sec c) hr).trans ?_
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => h0 r hr a b fun e => ?_
      exact (Finset.mem_compl.1 ha) ((hSec c a).2 (e.trans ((hSec c b).1 hb)))
    have h3 : M.μ.real ({ω | M.X 0 ω ∈ Sec c} ∩ {ω | ∃ s ∈ Icc 0 M.T, M.X s ω ∉ Sec c}) = 0 := by
      refine le_antisymm (h1.trans (le_of_eq ?_)) measureReal_nonneg
      refine h2.trans ?_
      simp
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h3
  have hall : ∀ᵐ ω ∂M.μ, ∀ c, ω ∉ {ω | M.X 0 ω ∈ Sec c} ∩ {ω | ∃ s ∈ Icc 0 M.T, M.X s ω ∉ Sec c} :=
    ae_all_iff.2 fun c => measure_eq_zero_iff_ae_notMem.1 (hz c)
  filter_upwards [hall] with ω hω t ht
  have h1 := hω (M.X 0 ω)
  by_contra h
  exact h1 ⟨(hSec _ _).2 rfl, t, ht, fun h' => h ((hSec _ _).1 h')⟩

theorem proof_11_4 : claim_11_4 := by
  constructor
  · intro 𝒞 H _ _ _ _ ħ R Ham q hħ hH i ii iii iii'
    have e1 : i ↔ ii := proof_6_4.2 𝒞 H ħ R Ham q hħ hH
    have e2 : ii → iii := fun h ψ F _ hF c d hcd _ _ => hF c d (h c d hcd ψ)
    have hanti := fun ψ => curr_anti (ħ := ħ) (R := R) hH ψ
    have e3 : iii → iii' := fun h ψ c d hcd hc hd => by
      refine h ψ (jpos (curr ħ R Ham ψ)) (pos_admissible (hanti ψ)) (fun c d h0 => ?_) c d hcd hc hd
      show max _ 0 = _
      rw [h0]; simp
    have e4 : iii' → ii := by
      intro h c d hcd ψ
      by_cases hc : bornW R ψ c = 0
      · rw [hanti, curr_zero _ _ _ hc, neg_zero]
      by_cases hd : bornW R ψ d = 0
      · exact curr_zero _ _ _ hd
      have hc' := lt_of_le_of_ne (bornW_nonneg R ψ c) (Ne.symm hc)
      have hd' := lt_of_le_of_ne (bornW_nonneg R ψ d) (Ne.symm hd)
      have a1 : max (curr ħ R Ham ψ c d) 0 = 0 := h ψ c d hcd hc' hd'
      have a2 : max (curr ħ R Ham ψ d c) 0 = 0 := h ψ d c (Ne.symm hcd) hd' hc'
      have a3 := hanti ψ c d
      have a4 := le_max_left (curr ħ R Ham ψ c d) 0
      have a5 := le_max_left (curr ħ R Ham ψ d c) 0
      linarith
    exact ⟨e1, ⟨fun h => e2 (e1.1 h), fun h => e1.2 (e4 (e3 h))⟩,
      ⟨fun h => e3 (e2 (e1.1 h)), fun h => e1.2 (e4 h)⟩⟩
  · intro 𝒞 H Ω _ _ _ _ _ _ M q hc hres
    refine sector_persist M q fun t ht c d hcd => ?_
    have hJ := (proof_6_4.2 𝒞 H M.ħ M.R (M.Ham t) q M.coh.hbar (M.coh.herm t)).1 (hc t ht) c d hcd
      (M.ψ t)
    have h1 : M.F c d t - M.F d c t = curr M.ħ M.R (M.Ham t) (M.ψ t) c d :=
      (M.traffic t ht).2.2.1 c d fun e => hcd (by rw [e])
    rw [hJ] at h1
    have h2 := hres t ht c d hcd
    have h3 : M.F d c t = M.F c d t := by linarith
    rwa [h3, min_self] at h2

end Nightfall.Monograph
