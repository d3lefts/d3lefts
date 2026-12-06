import GETaskPhysicalExact
import GETaskBinaryDual

namespace Nightfall.GEv6.TaskPricing
open Finset
open Nightfall.GEv6.SliceCircuit
open Nightfall.AllOrder.Quantum
open Nightfall.StructuralInformation.T2UniformParseval
noncomputable section

variable {V A : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable (W : Submodule (ZMod 2) V) [Fintype W] [DecidableEq W]

/-- The target is the restriction of the actual uniform binary-linear secret
to the task subspace, not the nuisance part of a chosen splitting. -/
def binaryTaskTarget (f : V →ₗ[ZMod 2] ZMod 2) : AddChar W ℂ :=
  binaryDualCharacterEquiv (f.comp W.subtype)

theorem binary_target_eq_restriction (U : Submodule (ZMod 2) V)
    (e : (W × U) ≃+ V) (he : ∀ w u, e (w,u) = (w : V)+(u : V))
    (f : V →ₗ[ZMod 2] ZMod 2) :
    binaryTaskTarget W f = restrictTaskCharacter e (binaryDualCharacterEquiv f) := by
  ext w
  change signOfBinary (f (w : V)) = signOfBinary (f (e (w,0)))
  rw [he]
  simp

variable [Fintype (V →ₗ[ZMod 2] ZMod 2)]
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Average success for a uniform binary-linear secret and the literal
phase oracle indexed by the original query alphabet. -/
def binaryTaskRecovery (label : A → V) (P : A → E →ₗ[ℂ] E)
    (gate : ℕ → E →ₗ[ℂ] E) (ψ : E) (n : ℕ)
    (M : AddChar W ℂ → E →ₗ[ℂ] F) : ℝ :=
  (∑ f : V →ₗ[ZMod 2] ZMod 2,
    ‖M (binaryTaskTarget W f) (run P gate ψ n
      (fun _ a => if f (label a)=0 then 1 else -1))‖^2) / Fintype.card V

theorem binary_recovery_eq_ambient (U : Submodule (ZMod 2) V)
    [Fintype U] [DecidableEq U] (e : (W × U) ≃+ V)
    (he : ∀ w u, e (w,u) = (w : V)+(u : V)) (label : A → V)
    (P : A → E →ₗ[ℂ] E) (gate : ℕ → E →ₗ[ℂ] E) (ψ : E)
    (n : ℕ) (M : AddChar W ℂ → E →ₗ[ℂ] F) :
    binaryTaskRecovery W label P gate ψ n M =
      ambientQuantumRecovery e label P gate ψ n M := by
  classical
  unfold binaryTaskRecovery ambientQuantumRecovery
  congr 1
  let g := fun s : AddChar V ℂ =>
    ‖M (restrictTaskCharacter e s)
      (run P gate ψ n (fun _ a => sign s (label a)))‖^2
  calc
    _ = ∑ f : V →ₗ[ZMod 2] ZMod 2, g (binaryDualCharacterEquiv f) := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [g,binary_target_eq_restriction W U e he,binaryDualChar_phase]
    _ = ∑ s : AddChar V ℂ, g s := Equiv.sum_comp binaryDualCharacterEquiv g

theorem binary_task_quantum_upper (label : A → V)
    (P : A → E →ₗ[ℂ] E) (gate : ℕ → E →ₗ[ℂ] E) (ψ : E)
    (n : ℕ) (M : AddChar W ℂ → E →ₗ[ℂ] F) (hM : CompleteMeasurement M)
    (hnorm : ∀ f : V →ₗ[ZMod 2] ZMod 2,
      ‖run P gate ψ n (fun _ a => if f (label a)=0 then 1 else -1)‖=1) :
    binaryTaskRecovery W label P gate ψ n M ≤
      (intrinsicTaskSlice W label n : ℝ) / 2^Module.finrank (ZMod 2) W := by
  classical
  obtain ⟨U,e,he⟩ := task_subspace_has_additive_split W
  letI : Fintype U := Fintype.ofFinite U
  rw [binary_recovery_eq_ambient W U e he]
  apply actual_ambient_task_upper W U e he label P gate ψ n M hM
  intro s
  let f := (binaryDualCharacterEquiv (V := V)).symm s
  have hf : binaryDualCharacterEquiv f = s := Equiv.apply_symm_apply _ _
  simpa only [← hf,binaryDualChar_phase] using hnorm f

/-- The explicit query circuit, expressed on the binary secret. Its
phase at each oracle call is the literal sign of the selected parity. -/
def binaryTaskCircuit (label : A → V) (f : V →ₗ[ZMod 2] ZMod 2)
    (a0 : A) (c : W → ℂ) (n : ℕ) (b : W → Fin n → A) : Register W A :=
  fullOracleCircuit W label (binaryDualCharacterEquiv f) a0 c n b

theorem binary_task_normalized_attainment (label : A → V) (a0 : A)
    (h0 : label a0=0) (n : ℕ) :
    let p : ℝ := (intrinsicTaskSlice W label n : ℝ) / 2^Module.finrank (ZMod 2) W
    ∃ (S : Finset W) (b : W → Fin n → A),
      energy (embed (uniformSlice S) (fun _ => a0)) = 1 ∧
      ∀ f : V →ₗ[ZMod 2] ZMod 2,
        let v := binaryTaskCircuit W label f a0 (uniformSlice S) n b
        energy v = 1 ∧ (∑ h, fullRegisterOutcome v h) = 1 ∧
          fullRegisterOutcome v (binaryTaskTarget W f) = p := by
  classical
  obtain ⟨U,e,he⟩ := task_subspace_has_additive_split W
  letI : Fintype U := Fintype.ofFinite U
  obtain ⟨S,b,hE,h⟩ := actual_ambient_task_attainment W U e he label a0 h0 n
  refine ⟨S,b,hE,?_⟩
  intro f
  simpa only [binaryTaskCircuit,binary_target_eq_restriction W U e he] using
    h (binaryDualCharacterEquiv f)

/-- Both classical pricing and binary-secret quantum recovery at the same
intrinsic slice size, with zero-failure specialization and explicit attainment.
This is an assembly of the already replayed intrinsic and physical endpoints. -/
theorem binary_task_curve (label : A → V) (a0 : A) (h0 : label a0=0)
    (n : ℕ) (eps : ℝ) (heps : 0 ≤ eps) :
    let p : ℝ := (intrinsicTaskSlice W label n : ℝ) / 2^Module.finrank (ZMod 2) W
    IsLeast {c : ℝ | ∃ Q, intrinsicTaskLaws W label n eps Q ∧ ambientPriceBits Q = c}
      (binaryKL (max p (1-eps)) p / Real.log 2) ∧
    IsLeast {c : ℝ | ∃ Q, intrinsicTaskLaws W label n 0 Q ∧ ambientPriceBits Q = c}
      (-Real.log p / Real.log 2) ∧
    (∀ (P : A → E →ₗ[ℂ] E) (gate : ℕ → E →ₗ[ℂ] E) (ψ : E)
      (M : AddChar W ℂ → E →ₗ[ℂ] F), CompleteMeasurement M →
      (∀ f : V →ₗ[ZMod 2] ZMod 2,
        ‖run P gate ψ n (fun _ a => if f (label a)=0 then 1 else -1)‖=1) →
      binaryTaskRecovery W label P gate ψ n M ≤ p) ∧
    (∃ (S : Finset W) (b : W → Fin n → A),
      energy (embed (uniformSlice S) (fun _ => a0)) = 1 ∧
      ∀ f : V →ₗ[ZMod 2] ZMod 2,
        let v := binaryTaskCircuit W label f a0 (uniformSlice S) n b
        energy v = 1 ∧ (∑ h, fullRegisterOutcome v h) = 1 ∧
          fullRegisterOutcome v (binaryTaskTarget W f) = p) := by
  obtain ⟨hc,hz⟩ := intrinsic_task_classical_curve W label a0 h0 n eps heps
  refine ⟨?_,?_,?_,binary_task_normalized_attainment W label a0 h0 n⟩
  · simpa only [binary_subspace_card W,Nat.cast_pow,Nat.cast_ofNat] using hc
  · simpa only [binary_subspace_card W,Nat.cast_pow,Nat.cast_ofNat] using hz
  · intro P gate ψ M hM hnorm
    exact binary_task_quantum_upper W label P gate ψ n M hM hnorm

end
end Nightfall.GEv6.TaskPricing
