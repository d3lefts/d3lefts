import GEParityPath
import AllOrderQuantumPath

/-! The arbitrary phase-query lower bound for a nonzero binary parity.
Every path has a frequency in the t-word ball. The squared norm of an
arbitrary linear measurement amplitude has zero Fourier coefficient at
a parity outside the 2t-word ball. Hence the average success probability
of a normalized circuit with a complete binary measurement is 1/2. -/
namespace Nightfall.GEv6.ParityPath
open Finset
open Nightfall.StructuralInformation.T2UniformParseval
open Nightfall.AllOrder.Quantum

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {J : Type*} [Fintype J]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem signed_norm_expansion (s : AddChar G ℂ) (freq : J → G) (v : J → F) :
    ‖∑ j, (sign s (freq j) : ℂ) • v j‖^2 =
      ∑ i, ∑ j, (sign s (freq i)*sign s (freq j)) * (inner ℂ (v i) (v j)).re := by
  classical
  have hre (r : ℝ) : ((r : ℂ)^2).re = r^2 := by
    simp [pow_two, Complex.mul_re]
  calc
    _ = (inner ℂ (∑ j, (sign s (freq j) : ℂ) • v j)
        (∑ j, (sign s (freq j) : ℂ) • v j)).re := by
      rw [inner_self_eq_norm_sq_to_K]
      exact (hre _).symm
    _ = _ := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem parity_signed_energy_zero (h₂ : ∀ x : G, x+x=0)
    (R : Finset G) (t : ℕ) (u : G) (hu : ¬ WordBall R (t+t) u)
    (freq : J → G) (hf : ∀ j, WordBall R t (freq j)) (v : J → F) :
    (∑ s : AddChar G ℂ, sign s u *
      ‖∑ j, (sign s (freq j) : ℂ) • v j‖^2) = 0 := by
  classical
  have hv (i j : J) :
      (∑ s : AddChar G ℂ, sign s u * (sign s (freq i)*sign s (freq j))) = 0 := by
    have hn : u ≠ freq i+freq j := by
      intro he
      exact hu ((word_ball_split R t t u).mpr ⟨freq i,freq j,hf i,hf j,he.symm⟩)
    calc
      _ = ∑ s : AddChar G ℂ, sign s u * sign s (freq i+freq j) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [sign_mul h₂ s (freq i) (freq j)]
      _ = 0 := by rw [sign_orthog h₂]; simp [hn]
  simp_rw [signed_norm_expansion, Finset.mul_sum]
  calc
    _ = ∑ i : J, ∑ j : J,
        (∑ s : AddChar G ℂ, sign s u * (sign s (freq i)*sign s (freq j))) *
          (inner ℂ (v i) (v j)).re := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = 0 := by simp [hv]

end

section
variable {G A : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype A] [DecidableEq A]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def wordFrequency (label : A → G) {t : ℕ} (b : Fin t → A) : G :=
  ∑ j, label (b j)

theorem word_frequency_in_ball (R : Finset G) (label : A → G)
    (hR : ∀ a, label a ∈ R) :
    ∀ (t : ℕ) (b : Fin t → A), WordBall R t (wordFrequency label b) := by
  intro t
  induction t with
  | zero =>
    intro b
    refine ⟨[],by simp,by simp,?_⟩
    simp [wordFrequency]
  | succ t ih =>
    intro b
    obtain ⟨l,hl,hmem,hs⟩ := ih (fun i => b i.succ)
    refine ⟨label (b 0)::l,?_,?_,?_⟩
    · simp only [List.length_cons]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with he | he
      · rw [he]; exact hR _
      · exact hmem _ he
    · rw [List.sum_cons,hs]
      unfold wordFrequency
      rw [Fin.sum_univ_succ]

theorem sign_word_frequency (h₂ : ∀ x : G, x+x=0)
    (s : AddChar G ℂ) (label : A → G) (t : ℕ) (b : Fin t → A) :
    (∏ j, sign s (label (b j))) = sign s (wordFrequency label b) := by
  classical
  unfold wordFrequency
  generalize (Finset.univ : Finset (Fin t)) = S
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | @insert a S ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,sign_mul h₂]

theorem actual_parity_path_expansion (h₂ : ∀ x : G, x+x=0)
    (label : A → G) (P : A → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E)
    (ψ : E) (M : E →ₗ[ℂ] F) (t : ℕ) (s : AddChar G ℂ) :
    M (run P U ψ t (fun _ a => sign s (label a))) =
      ∑ b : Fin t → A, (sign s (wordFrequency label b) : ℂ) • M (path P U ψ t b) := by
  rw [run_path_expansion]
  simp only [map_sum, map_smul, sign_word_frequency h₂]

theorem actual_parity_energy_zero (h₂ : ∀ x : G, x+x=0)
    (R : Finset G) (label : A → G) (hR : ∀ a, label a ∈ R)
    (P : A → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E)
    (ψ : E) (M : E →ₗ[ℂ] F) (t : ℕ) (u : G)
    (hu : ¬ WordBall R (t+t) u) :
    (∑ s : AddChar G ℂ, sign s u *
      ‖M (run P U ψ t (fun _ a => sign s (label a)))‖^2) = 0 := by
  simp_rw [actual_parity_path_expansion h₂ label P U ψ M t]
  exact parity_signed_energy_zero h₂ R t u hu (wordFrequency label)
    (word_frequency_in_ball R label hR t) (fun b => M (path P U ψ t b))

noncomputable def parityAverageSuccess (label : A → G) (P : A → E →ₗ[ℂ] E)
    (U : ℕ → E →ₗ[ℂ] E) (ψ : E) (Mp Mm : E →ₗ[ℂ] F)
    (t : ℕ) (u : G) : ℝ := by
  classical
  exact (∑ s : AddChar G ℂ,
    if sign s u = 1 then ‖Mp (run P U ψ t (fun _ a => sign s (label a)))‖^2
    else ‖Mm (run P U ψ t (fun _ a => sign s (label a)))‖^2) /
      (Fintype.card (AddChar G ℂ) : ℝ)

/-- Any normalized actual path-expanded circuit, with any complete
binary measurement amplitudes, has chance-level average success
when the task frequency lies outside the double query ball. -/
theorem parity_average_chance (h₂ : ∀ x : G, x+x=0)
    (R : Finset G) (label : A → G) (hR : ∀ a, label a ∈ R)
    (P : A → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E)
    (ψ : E) (Mp Mm : E →ₗ[ℂ] F) (t : ℕ) (u : G)
    (hu : ¬ WordBall R (t+t) u)
    (hnorm : ∀ s : AddChar G ℂ, ‖run P U ψ t (fun _ a => sign s (label a))‖ = 1)
    (hM : ∀ x : E, ‖Mp x‖^2+‖Mm x‖^2=‖x‖^2) :
    parityAverageSuccess label P U ψ Mp Mm t u = 1/2 := by
  classical
  let p := fun s : AddChar G ℂ => ‖Mp (run P U ψ t (fun _ a => sign s (label a)))‖^2
  let m := fun s : AddChar G ℂ => ‖Mm (run P U ψ t (fun _ a => sign s (label a)))‖^2
  have hsum (s : AddChar G ℂ) : p s+m s=1 := by
    dsimp [p,m]
    rw [hM,hnorm,one_pow]
  have he (s : AddChar G ℂ) :
      (if sign s u = 1 then p s else m s) = (1+sign s u*(p s-m s))/2 := by
    rcases phase_sign_cases h₂ s u with h | h
    · rw [h,if_pos rfl]
      linarith [hsum s]
    · rw [h]
      norm_num
      linarith [hsum s]
  have hp : (∑ s : AddChar G ℂ, sign s u*p s) = 0 :=
    actual_parity_energy_zero h₂ R label hR P U ψ Mp t u hu
  have hm : (∑ s : AddChar G ℂ, sign s u*m s) = 0 :=
    actual_parity_energy_zero h₂ R label hR P U ψ Mm t u hu
  change (∑ s : AddChar G ℂ, if sign s u=1 then p s else m s) /
    (Fintype.card (AddChar G ℂ) : ℝ) = 1/2
  simp_rw [he]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,hp,hm,sub_zero,add_zero]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have hn : (Fintype.card (AddChar G ℂ) : ℝ) ≠ 0 := by positivity
  field_simp [hn]

theorem parity_lower_budget (h₂ : ∀ x : G, x+x=0)
    (R : Finset G) (label : A → G) (hR : ∀ a, label a ∈ R)
    (P : A → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E)
    (ψ : E) (Mp Mm : E →ₗ[ℂ] F) (t : ℕ) (u : G)
    (h : ∃ q, WordBall R q u)
    (hnorm : ∀ s : AddChar G ℂ, ‖run P U ψ t (fun _ a => sign s (label a))‖ = 1)
    (hM : ∀ x : E, ‖Mp x‖^2+‖Mm x‖^2=‖x‖^2)
    (hs : 1/2 < parityAverageSuccess label P U ψ Mp Mm t u) :
    (parityLength R u h+1)/2 ≤ t := by
  by_contra! hn
  have hu : ¬ WordBall R (t+t) u := by
    intro hu
    have hl := (parity_length_iff R u h _).mp hu
    omega
  rw [parity_average_chance h₂ R label hR P U ψ Mp Mm t u hu hnorm hM] at hs
  exact (lt_irrefl _ hs)

end
end Nightfall.GEv6.ParityPath
