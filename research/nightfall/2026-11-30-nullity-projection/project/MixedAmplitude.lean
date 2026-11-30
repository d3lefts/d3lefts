import TerminalConsequences
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable {F A : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype A]

abbrev EnsembleSpace (A F : Type*) := PiLp 2 (fun _ : A=>F)

def ensemblePoly (p : A→Poly I F) (w : A→ℝ) : Poly I (EnsembleSpace A F) :=
  fun S=>WithLp.toLp 2 (fun j=>Real.sqrt (w j) • p j S)

theorem ensemble_eval (p : A→Poly I F) (w : A→ℝ) (x : I→ℝ) :
    evaluate (ensemblePoly p w) x =
      WithLp.toLp 2 (fun j=>Real.sqrt (w j) • evaluate (p j) x) := by
  ext j
  simp only [evaluate,ensemblePoly,PiLp.toLp_apply,PiLp.sum_apply,PiLp.smul_apply,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [smul_comm]

theorem ensemble_degree (p : A→Poly I F) (w : A→ℝ) (d : ℕ)
    (hp : ∀ j,Degree d (p j)) : Degree d (ensemblePoly p w) := by
  intro S hS
  ext j
  simp [ensemblePoly,hp j S hS]

theorem ensemble_norm_sq (p : A→Poly I F) (w : A→ℝ)
    (hw : ∀ j,0≤w j) (x : I→ℝ) :
    ‖evaluate (ensemblePoly p w) x‖^2=∑ j,w j*‖evaluate (p j) x‖^2 := by
  rw [ensemble_eval,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j _
  simp only [PiLp.toLp_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (hw j)]

theorem ensemble_bounded (p : A→Poly I F) (w : A→ℝ)
    (hw : ∀ j,0≤w j) (hm : ∑ j,w j=1) (hp : ∀ j,Bounded (p j) 1) :
    Bounded (ensemblePoly p w) 1 := by
  intro x hx
  have h : ‖evaluate (ensemblePoly p w) x‖^2≤1 := by
    rw [ensemble_norm_sq p w hw]
    calc
      _ ≤ ∑ j,w j*1 := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
        (by nlinarith [hp j x hx,norm_nonneg (evaluate (p j) x)]) (hw j))
      _ = 1 := by simpa using hm
  nlinarith [norm_nonneg (evaluate (ensemblePoly p w) x)]

theorem ensemble_finrank [FiniteDimensional ℝ F] :
    Module.finrank ℝ (EnsembleSpace A F)=Fintype.card A*Module.finrank ℝ F := by
  rw [(WithLp.linearEquiv 2 ℝ (A→F)).finrank_eq,Module.finrank_pi]
  simp

/-- Exact finite-ensemble rank multiplier. The mixture weights are
absorbed into a Hilbert direct sum, so there is no union of query sets. -/
theorem ensemble_amplitude_simulation [FiniteDimensional ℝ F] [Nontrivial F]
    (a : I→V) (p : A→Poly I F) (w : A→ℝ) (d : ℕ) (hd : 0<d)
    (hp : ∀ j,Degree d (p j)) (hb : ∀ j,Bounded (p j) 1)
    (hw : ∀ j,0≤w j) (hm : ∑ j,w j=1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I,∃ g : Poly I (EnsembleSpace A F),
      J.card≤min (Fintype.card I)
        ⌈(K a d:ℝ)*(D d*W d)^2/
          ((sphereA (Fintype.card A*Module.finrank ℝ F))^2*(ε^2*δ))⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>∑ j,w j*‖evaluate (p j) (source a s)‖^2)
        (fun s=>min 1 (‖evaluate g (source a s)‖^2)) ε≤δ := by
  have hA : 0<Fintype.card A := by
    by_contra! h
    have hz : Fintype.card A=0 := by omega
    letI : IsEmpty A := Fintype.card_eq_zero_iff.mp hz
    simp at hm
  let G := EnsembleSpace A F
  have hr : 0<Module.finrank ℝ G := by
    change 0<Module.finrank ℝ (EnsembleSpace A F)
    rw [ensemble_finrank]
    exact Nat.mul_pos hA Module.finrank_pos
  letI : FiniteDimensional ℝ G := Module.finite_of_finrank_pos hr
  letI : Nontrivial G := Module.nontrivial_of_finrank_pos hr
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  obtain ⟨J,g,hJ,hs,herr⟩ := amplitude_at_risk a (ensemblePoly p w) d hd
    (ensemble_degree p w d hp) (ensemble_bounded p w hw hm hb) ε δ hε hδ
  refine ⟨J,g,by simpa [G,ensemble_finrank] using hJ,hs,?_⟩
  simpa only [ensemble_norm_sq p w hw] using herr

end
end Nightfall.BinaryCharacterV1
