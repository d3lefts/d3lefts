import GETaskPhysicalExact
import GETaskBinaryDual

/-! Theorem 10.1: literal binary-linear secrets, physical phase queries,
complete measurements, and classical generation over the same ambient ball. -/
namespace Nightfall.GEv6.TaskPricing
open Finset Nightfall.GEv6.SliceCircuit Nightfall.AllOrder.Quantum
open Nightfall.StructuralInformation.T2UniformParseval
noncomputable section

variable {V A : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

variable (W : Submodule (ZMod 2) V) [Fintype W] [DecidableEq W]

def binaryRestriction (s : Module.Dual (ZMod 2) V) : Module.Dual (ZMod 2) W :=
  s.comp W.subtype

theorem binary_restriction_transport (U : Submodule (ZMod 2) V)
    (e : (W × U) ≃+ V) (he : ∀ w u, e (w,u) = (w : V)+(u : V))
    (s : Module.Dual (ZMod 2) V) :
    restrictTaskCharacter e (binaryDualCharacterEquiv s) =
      binaryDualCharacterEquiv (binaryRestriction W s) := by
  ext w
  change signOfBinary (s (e (w,0))) = signOfBinary (s w.val)
  rw [he,Submodule.coe_zero,add_zero]

def literalBinaryPhase (s : Module.Dual (ZMod 2) V) (v : V) : ℝ :=
  if s v = 0 then 1 else -1

theorem literal_binary_oracle_step (s : Module.Dual (ZMod 2) V) (label : A → V)
    (a0 : A) (b : W → A) (v : Register W A) :
    fullOracleStep W label (binaryDualCharacterEquiv s) a0 b v =
      lookupGate a0 b (fun w a => literalBinaryPhase s (label a) • lookupGate a0 b v w a) := by
  unfold fullOracleStep
  simp only [binaryDualChar_phase,literalBinaryPhase]

variable [Fintype (Module.Dual (ZMod 2) V)] [Fintype (Module.Dual (ZMod 2) W)]
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def binaryTaskRecovery (label : A → V) (P : A → E →ₗ[ℂ] E)
    (gate : ℕ → E →ₗ[ℂ] E) (ψ : E) (n : ℕ)
    (M : Module.Dual (ZMod 2) W → E →ₗ[ℂ] F) : ℝ :=
  (∑ s : Module.Dual (ZMod 2) V, ‖M (binaryRestriction W s)
    (run P gate ψ n (fun _ a => literalBinaryPhase s (label a)))‖^2) /
    Fintype.card (Module.Dual (ZMod 2) V)

theorem binary_task_oracle_optimum_upper (label : A → V) (P : A → E →ₗ[ℂ] E)
    (gate : ℕ → E →ₗ[ℂ] E) (ψ : E) (n : ℕ)
    (M : Module.Dual (ZMod 2) W → E →ₗ[ℂ] F)
    (hM : ∀ x : E, (∑ y, ‖M y x‖^2) = ‖x‖^2)
    (hnorm : ∀ s : Module.Dual (ZMod 2) V,
      ‖run P gate ψ n (fun _ a => literalBinaryPhase s (label a))‖ = 1) :
    binaryTaskRecovery W label P gate ψ n M ≤
      (intrinsicTaskSlice W label n : ℝ) / 2^Module.finrank (ZMod 2) W := by
  classical
  obtain ⟨U,e,he⟩ := task_subspace_has_additive_split W
  letI : Fintype U := Fintype.ofFinite U
  let M' : AddChar W ℂ → E →ₗ[ℂ] F := fun y => M (binaryDualCharacterEquiv.symm y)
  have hM' : CompleteMeasurement M' := by
    intro x
    calc
      (∑ y : AddChar W ℂ, ‖M' y x‖^2) =
          ∑ y : Module.Dual (ZMod 2) W, ‖M y x‖^2 :=
        Equiv.sum_comp binaryDualCharacterEquiv.symm (fun y => ‖M y x‖^2)
      _ = ‖x‖^2 := hM x
  have hn' (s : AddChar V ℂ) :
      ‖run P gate ψ n (fun _ a => sign s (label a))‖ = 1 := by
    obtain ⟨f,rfl⟩ := binaryDualCharacterEquiv.surjective s
    simpa only [binaryDualChar_phase,literalBinaryPhase] using hnorm f
  have eq : binaryTaskRecovery W label P gate ψ n M =
      ambientQuantumRecovery e label P gate ψ n M' := by
    unfold binaryTaskRecovery ambientQuantumRecovery
    rw [Fintype.card_congr (binaryDualCharacterEquiv (V := V)),AddChar.card_eq]
    apply congrArg (fun y : ℝ => y / Fintype.card V)
    let g := fun s : AddChar V ℂ => ‖M' (restrictTaskCharacter e s)
      (run P gate ψ n (fun _ a => sign s (label a)))‖^2
    calc
      _ = ∑ s : Module.Dual (ZMod 2) V, g (binaryDualCharacterEquiv s) := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [g,binary_restriction_transport W U e he s,M',Equiv.symm_apply_apply,
          binaryDualChar_phase,literalBinaryPhase]
      _ = _ := Equiv.sum_comp binaryDualCharacterEquiv g
  rw [eq]
  exact actual_ambient_task_upper W U e he label P gate ψ n M' hM' hn'

theorem binary_task_oracle_and_classical_attainment (label : A → V)
    (a0 : A) (h0 : label a0 = 0) (n : ℕ) (eps : ℝ) (heps : 0 ≤ eps) :
    let p : ℝ := (intrinsicTaskSlice W label n : ℝ) / 2^Module.finrank (ZMod 2) W
    (∃ (S : Finset W) (b : W → Fin n → A),
      energy (embed (uniformSlice S) (fun _ => a0)) = 1 ∧
      ∀ s : Module.Dual (ZMod 2) V,
        let v := fullOracleCircuit W label (binaryDualCharacterEquiv s) a0 (uniformSlice S) n b
        energy v = 1 ∧
          (∑ f : Module.Dual (ZMod 2) W, fullRegisterOutcome v (binaryDualCharacterEquiv f)) = 1 ∧
          fullRegisterOutcome v (binaryDualCharacterEquiv (binaryRestriction W s)) = p) ∧
    IsLeast {c : ℝ | ∃ P, intrinsicTaskLaws W label n eps P ∧ ambientPriceBits P = c}
      (binaryKL (max p (1-eps)) p / Real.log 2) ∧
    IsLeast {c : ℝ | ∃ P, intrinsicTaskLaws W label n 0 P ∧ ambientPriceBits P = c}
      (-Real.log p / Real.log 2) := by
  classical
  dsimp only
  constructor
  · obtain ⟨U,e,he⟩ := task_subspace_has_additive_split W
    letI : Fintype U := Fintype.ofFinite U
    obtain ⟨S,b,hE,h⟩ := actual_ambient_task_attainment W U e he label a0 h0 n
    refine ⟨S,b,hE,?_⟩
    intro s
    have hs := h (binaryDualCharacterEquiv s)
    rw [binary_restriction_transport W U e he s] at hs
    obtain ⟨hE',hSum,hVal⟩ := hs
    let v := fullOracleCircuit W label (binaryDualCharacterEquiv s) a0 (uniformSlice S) n b
    refine ⟨hE',?_ ,hVal⟩
    exact (Equiv.sum_comp binaryDualCharacterEquiv (fullRegisterOutcome v)).trans hSum
  · simpa only [binary_subspace_card W,Nat.cast_pow,Nat.cast_ofNat] using
      intrinsic_task_classical_curve W label a0 h0 n eps heps

end
end Nightfall.GEv6.TaskPricing
