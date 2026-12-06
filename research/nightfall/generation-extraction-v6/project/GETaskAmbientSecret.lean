import GETaskLargestAmbient

namespace Nightfall.GEv6.TaskPricing
open Finset
open Nightfall.GEv6.SliceCircuit
open Nightfall.AllOrder.Quantum
open Nightfall.StructuralInformation.T2UniformParseval
noncomputable section
variable {W U V A : Type} [AddCommGroup W] [AddCommGroup U] [AddCommGroup V]

def restrictTaskCharacter (e : (W × U) ≃+ V) (s : AddChar V ℂ) : AddChar W ℂ :=
  ⟨fun w => s (e (w,0)),by
    change s (e (0 : W × U)) = 1
    rw [map_zero, AddChar.map_zero_eq_one],by
    intro w w'
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using
      (congrArg (fun v => s v) (map_add e (w,0) (w',0))).trans
        (s.map_add_eq_mul (e (w,0)) (e (w',0)))⟩

def restrictNuisanceCharacter (e : (W × U) ≃+ V) (s : AddChar V ℂ) : AddChar U ℂ :=
  ⟨fun u => s (e (0,u)),by
    change s (e (0 : W × U)) = 1
    rw [map_zero, AddChar.map_zero_eq_one],by
    intro u u'
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using
      (congrArg (fun v => s v) (map_add e (0,u) (0,u'))).trans
        (s.map_add_eq_mul (e (0,u)) (e (0,u')))⟩

def joinTaskCharacter (e : (W × U) ≃+ V) (yz : AddChar W ℂ × AddChar U ℂ) :
    AddChar V ℂ :=
  ⟨fun v => yz.1 (e.symm v).1 * yz.2 (e.symm v).2,by simp,by
    intro a b
    simp only [map_add, Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    ring⟩

def taskCharacterSplit (e : (W × U) ≃+ V) :
    AddChar V ℂ ≃ AddChar W ℂ × AddChar U ℂ where
  toFun s := (restrictTaskCharacter e s,restrictNuisanceCharacter e s)
  invFun := joinTaskCharacter e
  left_inv s := by
    ext v
    change s (e ((e.symm v).1,0)) * s (e (0,(e.symm v).2)) = s v
    rw [← AddChar.map_add_eq_mul,← map_add]
    simpa only [Prod.mk_add_mk,add_zero,zero_add,Prod.eta,e.apply_symm_apply]
  right_inv yz := by
    apply Prod.ext
    · ext w
      change yz.1 (e.symm (e (w,0))).1 * yz.2 (e.symm (e (w,0))).2 = yz.1 w
      simp
    · ext u
      change yz.1 (e.symm (e (0,u))).1 * yz.2 (e.symm (e (0,u))).2 = yz.2 u
      simp

theorem ambient_phase_eq_split [Fintype V] (e : (W × U) ≃+ V) (hV : ∀ v : V,v+v=0)
    (s : AddChar V ℂ) (v : V) :
    sign s v = sign ((taskCharacterSplit e s).1) (e.symm v).1 *
      sign ((taskCharacterSplit e s).2) (e.symm v).2 := by
  classical
  change sign s v = sign s (e ((e.symm v).1,0)) * sign s (e (0,(e.symm v).2))
  symm
  calc
    _ = sign s (e ((e.symm v).1,0) + e (0,(e.symm v).2)) :=
      (Nightfall.StructuralInformation.T2UniformParseval.sign_mul hV s _ _).symm
    _ = sign s v := by
      rw [← map_add]
      simpa only [Prod.mk_add_mk,add_zero,zero_add,Prod.eta,e.apply_symm_apply]

variable [Fintype W] [Fintype U] [Fintype V] [Fintype A]
  [DecidableEq W] [DecidableEq U] [DecidableEq V] [DecidableEq A]
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def ambientQuantumRecovery (e : (W × U) ≃+ V) (label : A → V)
    (P : A → E →ₗ[ℂ] E) (gate : ℕ → E →ₗ[ℂ] E) (ψ : E) (n : ℕ)
    (M : AddChar W ℂ → E →ₗ[ℂ] F) : ℝ :=
  (∑ s : AddChar V ℂ, ‖M (restrictTaskCharacter e s)
      (run P gate ψ n (fun _ a => sign s (label a)))‖^2) / Fintype.card V

theorem ambient_average_eq_split (e : (W × U) ≃+ V) (hV : ∀ v : V,v+v=0)
    (label : A → V) (P : A → E →ₗ[ℂ] E) (gate : ℕ → E →ₗ[ℂ] E)
    (ψ : E) (n : ℕ) (M : AddChar W ℂ → E →ₗ[ℂ] F) :
    ambientQuantumRecovery e label P gate ψ n M =
      actualQuantumRecovery (fun a => e.symm (label a)) P gate ψ n M := by
  unfold ambientQuantumRecovery actualQuantumRecovery
  have hc : Fintype.card V = Fintype.card W * Fintype.card U :=
    (Fintype.card_congr e.symm.toEquiv).trans (Fintype.card_prod W U)
  rw [hc,Nat.cast_mul]
  congr 1
  let f := fun yz : AddChar W ℂ × AddChar U ℂ =>
    ‖M yz.1 (run P gate ψ n
      (fun _ a => sign yz.1 (e.symm (label a)).1 * sign yz.2 (e.symm (label a)).2))‖^2
  have hf : (∑ s : AddChar V ℂ, f (taskCharacterSplit e s)) = ∑ yz, f yz :=
    Equiv.sum_comp (taskCharacterSplit e) f
  rw [Fintype.sum_prod_type] at hf
  convert hf using 1
  apply Finset.sum_congr rfl
  intro s _
  change _ = ‖M (restrictTaskCharacter e s)
    (run P gate ψ n (fun _ a => sign ((taskCharacterSplit e s).1) (e.symm (label a)).1 *
      sign ((taskCharacterSplit e s).2) (e.symm (label a)).2))‖^2
  simp_rw [← ambient_phase_eq_split e hV s]

end
end Nightfall.GEv6.TaskPricing
