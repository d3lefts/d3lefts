import GSConstant

/-! Local unitary phases preserve determination orders; affinely independent codes have
only local phases (Proposition 7.9). -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_localPhase {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) (x : Word ι) :
    ‖localPhase t x‖ = 1 := by
  unfold localPhase
  rw [norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs
  · exact norm_one
  · exact ht i

theorem mul_star_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

theorem star_localPhase (t : ι → ℂ) (x : Word ι) :
    localPhase (fun i => star (t i)) x = star (localPhase t x) := by
  unfold localPhase
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · exact star_one ℂ |>.symm
  · rfl

/-- Conjugation by the local unitary with diagonal `localPhase t`. -/
noncomputable def twist (t : ι → ℂ) (M : Op ι) : Op ι :=
  fun x y => localPhase t x * M x y * star (localPhase t y)

theorem twist_star {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) (M : Op ι) :
    twist (fun i => star (t i)) (twist t M) = M := by
  ext x y
  have h1 := mul_star_of_norm (norm_localPhase ht x)
  have h2 := mul_star_of_norm (norm_localPhase ht y)
  simp only [twist, star_localPhase, star_star]
  linear_combination (M x y * localPhase t y * star (localPhase t y)) * h1 + M x y * h2

theorem twist_star' {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) (M : Op ι) :
    twist t (twist (fun i => star (t i)) M) = M := by
  ext x y
  have h1 := mul_star_of_norm (norm_localPhase ht x)
  have h2 := mul_star_of_norm (norm_localPhase ht y)
  simp only [twist, star_localPhase, star_star]
  linear_combination (M x y * localPhase t y * star (localPhase t y)) * h1 + M x y * h2

theorem density_twist {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) {M : Op ι} (hM : density M) :
    density (twist t M) := by
  refine ⟨⟨fun x y => ?_, fun v => ?_⟩, ?_⟩
  · simp only [twist, star_mul', star_star]
    rw [hM.1.1 x y]
    ring
  · have h := hM.1.2 (fun y => star (localPhase t y) * v y)
    refine le_of_le_of_eq h (congrArg Complex.re ?_)
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [twist, star_mul', star_star]
    ring
  · rw [← hM.2]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := mul_star_of_norm (norm_localPhase ht x)
    simp only [twist]
    linear_combination (M x x) * h1

theorem localPhase_split (t : ι → ℂ) (A : Finset ι) (x : Word ι) :
    localPhase t x = localPhase (fun i : A => t i) (restrictWord A x) *
      ∏ i ∈ Aᶜ, (if x i = 0 then 1 else t i) := by
  unfold localPhase
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  exact (Finset.prod_coe_sort A (fun i => if x i = 0 then (1 : ℂ) else t i)).symm

theorem marginal_twist {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) (A : Finset ι) (M : Op ι)
    (p q : Word A) : marginal A (twist t M) p q =
      localPhase (fun i : A => t i) p * marginal A M p q *
        star (localPhase (fun i : A => t i) q) := by
  classical
  unfold marginal
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : restrictWord A x = p ∧ restrictWord A y = q ∧ outsideEq A x y
  · rw [if_pos h, if_pos h]
    obtain ⟨rfl, rfl, hout⟩ := h
    have hR : ∏ i ∈ Aᶜ, (if y i = 0 then (1 : ℂ) else t i) =
        ∏ i ∈ Aᶜ, (if x i = 0 then (1 : ℂ) else t i) :=
      Finset.prod_congr rfl fun i hi => by rw [hout i (Finset.mem_compl.mp hi)]
    have hn : ‖∏ i ∈ Aᶜ, (if x i = 0 then (1 : ℂ) else t i)‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      split_ifs
      · exact norm_one
      · exact ht i
    have h1 := mul_star_of_norm hn
    simp only [twist]
    rw [localPhase_split t A x, localPhase_split t A y, hR, star_mul']
    linear_combination (localPhase (fun i : A => t i) (restrictWord A x) * M x y *
      star (localPhase (fun i : A => t i) (restrictWord A y))) * h1
  · rw [if_neg h, if_neg h, mul_zero, zero_mul]

theorem agreement_twist {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) {k : ℕ} {M N : Op ι}
    (h : marginalAgreement k M N) : marginalAgreement k (twist t M) (twist t N) := by
  intro A hA
  ext p q
  rw [marginal_twist ht, marginal_twist ht, h A hA]

theorem uda_twist {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) {k : ℕ} {M : Op ι} (h : UDA k M) :
    UDA k (twist t M) := by
  have ht' : ∀ i, ‖star (t i)‖ = 1 := fun i => by rw [norm_star, ht i]
  refine ⟨density_twist ht h.1, fun N hN hag => ?_⟩
  have h1 := agreement_twist ht' hag
  rw [twist_star ht] at h1
  rw [← twist_star' ht N, h.2 _ (density_twist ht' hN) h1]

theorem detOrder_twist {t : ι → ℂ} (ht : ∀ i, ‖t i‖ = 1) (M : Op ι) :
    detOrder (twist t M) = detOrder M := by
  have ht' : ∀ i, ‖star (t i)‖ = 1 := fun i => by rw [norm_star, ht i]
  unfold detOrder
  congr 1
  ext k
  refine ⟨fun h => ?_, fun h => uda_twist ht h⟩
  have h1 := uda_twist ht' h
  rwa [twist_star ht] at h1

theorem phaseMemory_local (C : Code ι) {ζ : Word ι → ℂ} {θ : ℂ} {t : ι → ℂ} (hθ : ‖θ‖ = 1)
    (h : ∀ c ∈ C, ζ c = θ * localPhase t c) :
    phaseMemory C ζ = twist t (phaseMemory C (fun _ => 1)) := by
  have ha : ∀ x, phaseAmplitude C ζ x =
      θ * (localPhase t x * phaseAmplitude C (fun _ => 1) x) := by
    intro x
    by_cases hx : x ∈ C
    · simp only [phaseAmplitude, if_pos hx, h x hx]
      ring
    · simp only [phaseAmplitude, if_neg hx, mul_zero]
  ext x y
  have h1 := mul_star_of_norm hθ
  simp only [phaseMemory, twist, ha, star_mul']
  linear_combination (localPhase t x * phaseAmplitude C (fun _ => 1) x *
    (star (localPhase t y) * star (phaseAmplitude C (fun _ => 1) y))) * h1

theorem local_order (C : Code ι) {ζ : Word ι → ℂ} {θ : ℂ} {t : ι → ℂ} (hθ : ‖θ‖ = 1)
    (ht : ∀ i, ‖t i‖ = 1) (h : ∀ c ∈ C, ζ c = θ * localPhase t c) :
    detOrder (phaseMemory C ζ) = max (dualOrder C) (spanWeight C) := by
  rw [phaseMemory_local C hθ h, detOrder_twist ht, constant_order]

theorem signChar_local (u x : Word ι) :
    signChar u x = 1 * localPhase (fun i => if u i = 0 then 1 else -1) x := by
  classical
  have hm : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℂ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    intro a b
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl
    · simp
    · simp
    · simp
    · rw [z2_add_self, if_pos rfl, if_neg z2_one_ne]
      norm_num
  have hs : ∀ s : Finset ι, (if ∑ i ∈ s, u i * x i = 0 then (1 : ℂ) else -1) =
      ∏ i ∈ s, (if x i = 0 then 1 else if u i = 0 then 1 else -1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, hm, ih]
      congr 1
      rcases z2_cases (u i) with h1 | h1 <;> rcases z2_cases (x i) with h2 | h2 <;>
        simp [h1, h2]
  rw [one_mul]
  exact hs Finset.univ

/-- Every real function on the code is affine in the `0/1` coordinates. -/
def SolvesPhases (C : Code ι) : Prop :=
  ∀ φ : Word ι → ℝ, ∃ (θ₀ : ℝ) (θ : ι → ℝ), ∀ c ∈ C, φ c = θ₀ + ∑ i, realWord c i * θ i

theorem local_of_solves {C : Code ι} (hC : SolvesPhases C) {ζ : Word ι → ℂ}
    (hζ : ∀ c ∈ C, ‖ζ c‖ = 1) :
    ∃ (θ : ℂ) (t : ι → ℂ), ‖θ‖ = 1 ∧ (∀ i, ‖t i‖ = 1) ∧
      ∀ c ∈ C, ζ c = θ * localPhase t c := by
  obtain ⟨θ₀, θ, h⟩ := hC (fun c => Complex.arg (ζ c))
  refine ⟨Complex.exp ((θ₀ : ℂ) * Complex.I), fun i => Complex.exp ((θ i : ℂ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, fun i => Complex.norm_exp_ofReal_mul_I _,
    fun c hc => ?_⟩
  have h1 : ζ c = Complex.exp ((Complex.arg (ζ c) : ℂ) * Complex.I) := by
    have h2 := Complex.norm_mul_exp_arg_mul_I (ζ c)
    rw [hζ c hc, Complex.ofReal_one, one_mul] at h2
    exact h2.symm
  have h3 : localPhase (fun i => Complex.exp ((θ i : ℂ) * Complex.I)) c =
      Complex.exp (((∑ i, realWord c i * θ i : ℝ) : ℂ) * Complex.I) := by
    unfold localPhase
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : c i = 0
    · simp [realWord, hi]
    · simp [realWord, hi]
  rw [h1, h3, ← Complex.exp_add, h c hc]
  congr 1
  push_cast
  ring

theorem solves_of_affineIndependent {C : Code ι}
    (hC : AffineIndependent ℝ (fun c : C => realWord (c : Word ι))) : SolvesPhases C := by
  classical
  intro φ
  have h0 : realWord ((0 : C) : Word ι) = 0 := by
    funext i
    simp [realWord]
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : C)).mp hC
  letI : Fintype {x : C // x ≠ 0} := Fintype.ofFinite _
  let v : {x : C // x ≠ 0} → (ι → ℝ) := fun c => realWord ((c : C) : Word ι)
  have hv : LinearIndependent ℝ v := by
    have e : v = fun c : {x : C // x ≠ 0} =>
        realWord ((c : C) : Word ι) -ᵥ realWord ((0 : C) : Word ι) := by
      funext c
      rw [h0, vsub_eq_sub, sub_zero]
    rw [e]
    exact hli
  let Λ : ({x : C // x ≠ 0} → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun a => ∑ c, a c • v c
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hker : LinearMap.ker Λ = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun a ha => ?_
    funext c
    exact Fintype.linearIndependent_iff.mp hv a ha c
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Λ hker
  let ev : ({x : C // x ≠ 0} → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∑ c, a c * (φ ((c : C) : Word ι) - φ 0)
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
          RingHom.id_apply] }
  let f : (ι → ℝ) →ₗ[ℝ] ℝ := ev.comp G
  refine ⟨φ 0, fun i => f (fun j => if i = j then 1 else 0), fun c hc => ?_⟩
  have hf : ∑ i, realWord c i * f (fun j => if i = j then 1 else 0) = f (realWord c) := by
    rw [LinearMap.pi_apply_eq_sum_univ f (realWord c)]
    simp only [smul_eq_mul]
  rw [hf]
  by_cases hc0 : c = 0
  · have h0' : realWord c = 0 := by
      rw [hc0]
      exact h0
    rw [h0', map_zero, hc0, add_zero]
  · let c' : {x : C // x ≠ 0} := ⟨⟨c, hc⟩, fun h => hc0 (congrArg Subtype.val h)⟩
    have h1 : Λ (Pi.single c' 1) = realWord c := by
      show ∑ b, (Pi.single c' (1 : ℝ) : {x : C // x ≠ 0} → ℝ) b • v b = realWord c
      rw [Finset.sum_eq_single c']
      · rw [Pi.single_eq_same, one_smul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ c') h
    have h2 : G (realWord c) = Pi.single c' 1 := by
      rw [← h1]
      exact LinearMap.congr_fun hG (Pi.single c' 1)
    have h3 : f (realWord c) = φ c - φ 0 := by
      show ev (G (realWord c)) = _
      rw [h2]
      show ∑ b, (Pi.single c' (1 : ℝ) : {x : C // x ≠ 0} → ℝ) b *
        (φ ((b : C) : Word ι) - φ 0) = _
      rw [Finset.sum_eq_single c']
      · rw [Pi.single_eq_same, one_mul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ c') h
    rw [h3]
    ring

end Nightfall.GeometryOfStatistics
