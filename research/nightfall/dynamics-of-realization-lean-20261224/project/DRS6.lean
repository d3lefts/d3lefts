import DRS5

/-! # Section 6: stable records and leakage bounds (definitions and statements) -/

open MeasureTheory Set Filter
open scoped Matrix Kronecker ComplexOrder

namespace Nightfall.Realization

/-! ### 6.1–6.3: stable-record protocols -/

section Protocol
variable {n : ℕ} {S Ref E Ω : Type} [Fintype S] [DecidableEq S] [Fintype Ref] [DecidableEq Ref]
  [Fintype E] [DecidableEq E] {A : Fin n → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

/-- The joint space of the system, the reference (for mixed inputs) and all registers. -/
abbrev Joint (S Ref : Type) [Fintype S] [Fintype Ref] {n : ℕ} (A : Fin n → Type)
    [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] : Type :=
  EuclideanSpace ℂ (S × Ref × ∀ j, A j)

/-- An operator on the system and register `j`, extended by the identity. -/
noncomputable def ext (j : Fin n) (M : Matrix (S × A j) (S × A j) ℂ) :
    Joint S Ref A →L[ℂ] Joint S Ref A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => ∑ s, ∑ x, M (i.1, i.2.2 j) (s, x) *
        v (s, i.2.1, Function.update i.2.2 j x)
      map_add' := by
        intro v w; ext i
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v; ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => by ring }

/-- `1_S ⊗ Q`. -/
def onReg {j : Fin n} (Q : Matrix (A j) (A j) ℂ) : Matrix (S × A j) (S × A j) ℂ :=
  (1 : Matrix S S ℂ) ⊗ₖ Q

/-- The projector `R_h` on the prior record sector of the first `k` outcomes of the word `e`. -/
noncomputable def recP (Q : ∀ j, E → Matrix (A j) (A j) ℂ) (e : Fin n → E) :
    ℕ → (Joint S Ref A →L[ℂ] Joint S Ref A)
  | 0 => ContinuousLinearMap.id ℂ _
  | k + 1 => if h : k < n then (ext ⟨k, h⟩ (onReg (Q ⟨k, h⟩ (e ⟨k, h⟩)))).comp (recP Q e k)
      else recP Q e k

/-- The instrument (6.2): append the fresh register in its reference state, evolve, read the
pointer, trace out the register. -/
noncomputable def instr {j : Fin n} (z : A j) (U : Matrix (S × A j) (S × A j) ℂ)
    (Q : Matrix (A j) (A j) ℂ) (σ : Matrix S S ℂ) : Matrix S S ℂ :=
  fun s s' => ∑ x, ((onReg Q : Matrix (S × A j) (S × A j) ℂ) * U *
    (σ ⊗ₖ Matrix.single z z (1 : ℂ) : Matrix (S × A j) (S × A j) ℂ) * Uᴴ *
      (onReg Q : Matrix (S × A j) (S × A j) ℂ)) (s, x) (s', x)

/-- The chronological composition of the stages `k, …, k + m - 1` along the word `e`. -/
noncomputable def compose (z : ∀ j, A j)
    (U : ∀ j : Fin n, (Fin n → E) → Matrix (S × A j) (S × A j) ℂ)
    (Q : ∀ j, E → Matrix (A j) (A j) ℂ) (e : Fin n → E) (k : ℕ) (σ : Matrix S S ℂ) :
    ℕ → Matrix S S ℂ
  | 0 => σ
  | m + 1 => if h : k + m < n then
      instr (z ⟨k + m, h⟩) (U ⟨k + m, h⟩ e) (Q ⟨k + m, h⟩ (e ⟨k + m, h⟩))
        (compose z U Q e k σ m)
    else compose z U Q e k σ m

variable (S Ref E Ω A) in
/-- **S-1 and S-2.** An `n`-stage adaptive protocol. Each stage has its own coherent model on the
joint space, all stages share the probability space, the prior record projectors commute with the
stage Hamiltonian, the stage acts in the block of the history `e` as `U_{j,e}` on the system and the
fresh register, the terminal resolution refines old and new record sectors, and the next stage
starts in the record sector in which the previous one ended. -/
structure StableProtocol [MeasurableSpace Ω] where
  /-- purification of the input -/
  Ψ : S × Ref → ℂ
  unit : ∑ i, ‖Ψ i‖ ^ 2 = 1
  z : ∀ j, A j
  Q : ∀ j, E → Matrix (A j) (A j) ℂ
  Q_herm : ∀ j f, (Q j f)ᴴ = Q j f
  Q_mul : ∀ j f g, Q j f * Q j g = if f = g then Q j f else 0
  Q_sum : ∀ j, ∑ f, Q j f = 1
  U : ∀ j : Fin n, (Fin n → E) → Matrix (S × A j) (S × A j) ℂ
  U_unit : ∀ j e, (U j e)ᴴ * U j e = 1
  U_adapted : ∀ j e e', (∀ i < j, e i = e' i) → U j e = U j e'
  𝒞 : Fin n → Type
  fin : ∀ j, Fintype (𝒞 j)
  dec : ∀ j, DecidableEq (𝒞 j)
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  stage : ∀ j, Model (𝒞 j) (Joint S Ref A) Ω
  stage_μ : ∀ j, (stage j).μ = μ
  /-- the record word carried by a configuration label of stage `j`: only entries `≤ j` matter -/
  lab : ∀ j, 𝒞 j → Fin n → E
  commute : ∀ (j : Fin n) e t v, (stage j).Ham t (recP Q e j v) = recP Q e j ((stage j).Ham t v)
  /-- the representative is record-preserving: no symmetric residual across prior records -/
  residual : ∀ (j : Fin n), ∀ t ∈ Icc 0 (stage j).T, ∀ c d, (∃ i < j, lab j c i ≠ lab j d i) →
    min ((stage j).F c d t) ((stage j).F d c t) = 0
  acts : ∀ (j : Fin n) e, recP Q e j ((stage j).ψ (stage j).T) =
    ext j (U j e) (recP Q e j ((stage j).ψ 0))
  refines : ∀ (j : Fin n) c v, recP Q (lab j c) (j + 1) ((stage j).R.P c v) = (stage j).R.P c v
  start : ∀ h : 0 < n, (stage ⟨0, h⟩).ψ 0 = WithLp.toLp 2 fun i =>
    if i.2.2 = z then Ψ (i.1, i.2.1) else 0
  next : ∀ j (h : j + 1 < n), (stage ⟨j + 1, h⟩).ψ 0 =
    (stage ⟨j, by omega⟩).ψ (stage ⟨j, by omega⟩).T
  handover : ∀ j (h : j + 1 < n), ∀ᵐ ω ∂μ, ∀ i : Fin n, i.1 ≤ j →
    lab ⟨j + 1, h⟩ ((stage ⟨j + 1, h⟩).X 0 ω) i =
      lab ⟨j, by omega⟩ ((stage ⟨j, by omega⟩).X (stage ⟨j, by omega⟩).T ω) i

attribute [instance] StableProtocol.fin StableProtocol.dec

variable [MeasurableSpace Ω]

/-- The system input `ρ`, the reduction of its purification. -/
noncomputable def StableProtocol.ρ (P : StableProtocol S Ref E Ω A) : Matrix S S ℂ :=
  fun s s' => ∑ r, P.Ψ (s, r) * star (P.Ψ (s', r))

/-- The realized outcome of stage `j`: the pointer entry of the terminal label. -/
def StableProtocol.outcome (P : StableProtocol S Ref E Ω A) (j : Fin n) (ω : Ω) : E :=
  P.lab j ((P.stage j).X (P.stage j).T ω) j

/-- The composed instrument of the first `k` stages. -/
noncomputable def StableProtocol.comp (P : StableProtocol S Ref E Ω A) (e : Fin n → E) (k : ℕ) :
    Matrix S S ℂ := compose P.z P.U P.Q e 0 P.ρ k

end Protocol

/-- **Theorem 6.1.** Pathwise persistence of prior records, the transcript law (6.3) for every
prefix, total probability one, and the conditional operational state. -/
def claim_6_1 : Prop :=
  ∀ (n : ℕ) (S Ref E Ω : Type) [Fintype S] [DecidableEq S] [Fintype Ref] [DecidableEq Ref]
    [Fintype E] [DecidableEq E] (A : Fin n → Type) [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    [MeasurableSpace Ω] (P : StableProtocol S Ref E Ω A),
    (∀ j, ∀ᵐ ω ∂P.μ, ∀ t ∈ Icc 0 (P.stage j).T, ∀ i < j,
      P.lab j ((P.stage j).X t ω) i = P.lab j ((P.stage j).X 0 ω) i) ∧
    (∀ (e : Fin n → E), ∀ k ≤ n,
      ((P.μ.real {ω | ∀ j : Fin n, j.1 < k → P.outcome j ω = e j} : ℝ) : ℂ) =
        (P.comp e k).trace) ∧
    ∑ e : Fin n → E, (P.comp e n).trace = 1 ∧
    ∀ (e : Fin n → E), ∀ k ≤ n,
      0 < P.μ.real {ω | ∀ j : Fin n, j.1 < k → P.outcome j ω = e j} →
      let σ : Matrix S S ℂ := ((P.comp e k).trace)⁻¹ • P.comp e k
      σ.PosSemidef ∧ σ.trace = 1 ∧
        ((P.μ.real {ω | ∀ j : Fin n, P.outcome j ω = e j} /
          P.μ.real {ω | ∀ j : Fin n, j.1 < k → P.outcome j ω = e j} : ℝ) : ℂ) =
          (compose P.z P.U P.Q e k σ (n - k)).trace

/-! ### 6.4: leakage -/

/-- **Theorem 6.2.** `U` is the unitary propagator, `ρ₀` a density operator, `P` a projector. -/
def claim_6_2 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ħ T : ℝ) (Ham : ℝ → H →L[ℂ] H) (U : ℝ → H →L[ℂ] H) (P : H →L[ℂ] H) (ρ₀ : H →ₗ[ℂ] H),
    0 < ħ → 0 < T → (∀ t x y, inner ℂ (Ham t x) y = inner ℂ x (Ham t y)) →
    IntervalIntegrable Ham volume 0 T →
    AbsolutelyContinuousOnInterval U 0 T →
    (∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt U (-(Complex.I / ħ) • (Ham t).comp (U t)) t) →
    U 0 = ContinuousLinearMap.id ℂ H →
    (∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) → (∀ x, P (P x) = P x) →
    ρ₀.IsPositive → LinearMap.trace ℂ H ρ₀ = 1 →
    let Q : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - P
    (∀ x, Q (ρ₀ (Q x)) = 0) →
    ∀ t ∈ Icc 0 T,
      (LinearMap.trace ℂ H (Q.toLinearMap ∘ₗ (U t).toLinearMap ∘ₗ ρ₀ ∘ₗ
        (ContinuousLinearMap.adjoint (U t)).toLinearMap)).re ≤
      min 1 ((1 / ħ * ∫ s in (0:ℝ)..t, ‖(Ham s).comp P - P.comp (Ham s)‖) ^ 2)

/-- **Theorem 6.3.** `S` is the set of labels inside the prior record sectors. -/
def claim_6_3 : Prop :=
  ∀ (𝒞 H Ω : Type) [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [MeasurableSpace Ω] (M : Model 𝒞 H Ω) (S : Finset 𝒞),
    (∀ c, c ∉ S → bornW M.R (M.ψ 0) c = 0) → ∀ t ∈ Icc 0 M.T,
    M.μ.real {ω | ∃ s ∈ Icc 0 t, M.X s ω ∉ S} ≤
        min 1 (∫ s in (0:ℝ)..t, ∑ c ∈ Sᶜ, ∑ d ∈ S, M.F c d s) ∧
    ∀ (𝓗 : Type) (Rec : 𝓗 → H →L[ℂ] H) (lab : 𝒞 → 𝓗),
      (∀ h k, h ≠ k → ∀ x, Rec h (Rec k x) = 0) →
      (∀ c x, Rec (lab c) (M.R.P c x) = M.R.P c x) → (∀ c x, M.R.P c (Rec (lab c) x) = M.R.P c x) →
      (∀ s ∈ Icc 0 M.T, ∀ h x, M.Ham s (Rec h x) = Rec h (M.Ham s x)) →
      (∀ s ∈ Icc 0 M.T, ∀ c d, lab c ≠ lab d → min (M.F c d s) (M.F d c s) = 0) →
      (∀ c ∉ S, ∀ d ∈ S, lab c ≠ lab d) →
      (∀ s ∈ Icc 0 M.T, ∀ c ∉ S, ∀ d ∈ S, M.F c d s = 0) ∧
        M.μ.real {ω | ∃ s ∈ Icc 0 t, M.X s ω ∉ S} = 0

end Nightfall.Realization
