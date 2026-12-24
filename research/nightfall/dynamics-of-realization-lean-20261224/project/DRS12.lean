import DRS5
import DRS8

/-! # Additions of version 1.3: Theorems 5.6, 6.4, 6.5 and 8.8 (statements) -/

open MeasureTheory Set Filter

namespace Nightfall.Realization

/-- Nonnegative off-diagonal traffic with net current `J`. -/
def Admissible {C : Type} (J F : C → C → ℝ) : Prop :=
  (∀ c d, 0 ≤ F c d) ∧ (∀ c, F c c = 0) ∧ ∀ c d, c ≠ d → F c d - F d c = J c d

/-- **Theorem 5.6.** Elementary non-counterflow, least total traffic and the positive-part law are
the same condition on admissible traffic, and the least total is `½ ∑ |J|`. -/
def claim_5_6 : Prop :=
  ∀ (C : Type) [Fintype C] [DecidableEq C] (J : C → C → ℝ), (∀ c d, J c d = -J d c) → ∀ F : C → C → ℝ,
    (NonCounterflow J F ↔ F = posPart' J) ∧
    ((Admissible J F ∧ ∀ G, Admissible J G → ∑ c, ∑ d, F c d ≤ ∑ c, ∑ d, G c d) ↔
      F = posPart' J) ∧
    ∑ c, ∑ d, posPart' J c d = 1 / 2 * ∑ c, ∑ d, |J c d|

/-- **Theorem 6.4.** Vanishing cross-current for every state is vanishing of the Hamiltonian block;
for a resolved charge it is commutation with the Hamiltonian. -/
def claim_6_4 : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (P Q Ham : H →L[ℂ] H),
    (∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) → (∀ x y, inner ℂ (Q x) y = inner ℂ x (Q y)) →
    (∀ x, P (P x) = P x) → (∀ x, Q (Q x) = Q x) → (∀ x, P (Q x) = 0) →
    (∀ x y, inner ℂ (Ham x) y = inner ℂ x (Ham y)) →
    ((∀ x, Q (Ham (P x)) = 0) ↔ ∀ ψ, (inner ℂ ψ (Q (Ham (P ψ)))).im = 0) ∧
    ((∀ x, Q (Ham (P x)) = 0) ↔ ∀ u v, Q u = u → P v = v → inner ℂ u (Ham v) = 0)) ∧
  ∀ (𝒞 H : Type) [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ħ : ℝ) (R : Resolution 𝒞 H) (Ham : H →L[ℂ] H) (q : 𝒞 → ℝ), 0 < ħ →
    (∀ x y, inner ℂ (Ham x) y = inner ℂ x (Ham y)) →
    ((∀ x, Ham (∑ c, (q c : ℂ) • R.P c x) = ∑ c, (q c : ℂ) • R.P c (Ham x)) ↔
      ∀ c d, q c ≠ q d → ∀ ψ, curr ħ R Ham ψ c d = 0)

/-- `I_P(t)`, the commutator integral of Theorem 6.2. -/
noncomputable def commInt {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ħ : ℝ)
    (Ham : ℝ → H →L[ℂ] H) (P : H →L[ℂ] H) (t : ℝ) : ℝ :=
  1 / ħ * ∫ s in (0:ℝ)..t, ‖(Ham s).comp P - P.comp (Ham s)‖

/-- The Rabi Hamiltonian `(ħω/2) σ_x` on two cells. -/
noncomputable def rabiH (ħ ω : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![((ħ * ω / 2 : ℝ) : ℂ) * v 1, ((ħ * ω / 2 : ℝ) : ℂ) * v 0]
      map_add' := by intro v w; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by intro c v; ext i; fin_cases i <;> simp [mul_left_comm] }

/-- The coordinate projection onto cell `c`. -/
noncomputable def cellP (c : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => if i = c then v i else 0
      map_add' := by intro v w; ext i; by_cases h : i = c <;> simp [h]
      map_smul' := by intro a v; ext i; by_cases h : i = c <;> simp [h] }

/-- **Theorem 6.5.** The short-time ratio of the Born leakage to its bound, and the Rabi clock.
The last part holds for every model of C-1 to C-4 with the Rabi data on one period. -/
def claim_6_5 : Prop :=
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ħ T : ℝ) (Ham : ℝ → H →L[ℂ] H) (ψ : ℝ → H) (P : H →L[ℂ] H),
    IsCoherent ħ T Ham ψ → ContinuousOn Ham (Icc 0 T) →
    (∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) → (∀ x, P (P x) = P x) → P (ψ 0) = ψ 0 →
    let Q : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - P
    let V : H →L[ℂ] H := Q.comp ((Ham 0).comp P) + P.comp ((Ham 0).comp Q)
    V ≠ 0 →
    Tendsto (fun t => ‖Q (ψ t)‖ ^ 2 / commInt ħ Ham P t ^ 2) (nhdsWithin 0 (Ioi 0))
      (nhds (‖V (ψ 0)‖ ^ 2 / ‖V‖ ^ 2)) ∧ ‖V (ψ 0)‖ ^ 2 / ‖V‖ ^ 2 ≤ 1) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (ω : ℝ) (M : Model (Fin 2) (EuclideanSpace ℂ (Fin 2)) Ω),
    0 < ω → M.T = 2 * Real.pi / ω → M.R.P = cellP → (∀ t, M.Ham t = rabiH M.ħ ω) →
    M.ψ 0 = EuclideanSpace.single 0 1 →
    (∀ t ∈ Icc 0 M.T, NonCounterflow (curr M.ħ M.R (M.Ham t) (M.ψ t)) fun c d => M.F c d t) →
    (∀ t ∈ Icc 0 M.T, bornW M.R (M.ψ t) 1 = Real.sin (ω * t / 2) ^ 2 ∧
      commInt M.ħ M.Ham (cellP 0) t = ω * t / 2 ∧
      M.F 1 0 t = max (ω / 2 * Real.sin (ω * t)) 0) ∧
    Tendsto (fun t => bornW M.R (M.ψ t) 1 / commInt M.ħ M.Ham (cellP 0) t ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
    bornW M.R (M.ψ M.T) 1 = 0 ∧
    M.μ.real {w | ∃ s ∈ Icc 0 M.T, M.X s w ∉ ({0} : Finset (Fin 2))} = 1 ∧
    ∫ s in (0:ℝ)..M.T, ∑ c ∈ ({0} : Finset (Fin 2))ᶜ, ∑ d ∈ ({0} : Finset (Fin 2)), M.F c d s = 1

/-- **Theorem 8.8.** Inheritance of non-counterflow by a coarse pair, and uniqueness of the
defect. -/
def claim_8_8 : Prop :=
  ∀ (C A : Type) [Fintype C] (π : C → A) (J : C → C → ℝ), (∀ c d, J c d = -J d c) →
    ∀ a b, a ≠ b →
      (Gam π J a b = 0 ↔ (∀ c d, π c = a → π d = b → 0 ≤ J c d) ∨
        ∀ c d, π c = a → π d = b → J c d ≤ 0) ∧
      (agg π (posPart' J) a b * agg π (posPart' J) b a = 0 ↔ Gam π J a b = 0) ∧
      min (agg π (posPart' J) a b) (agg π (posPart' J) b a) = Gam π J a b ∧
      ∀ G : ℝ, agg π (posPart' J) a b = max (agg π J a b) 0 + G → G = Gam π J a b

end Nightfall.Realization
