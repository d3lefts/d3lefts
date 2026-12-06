import GSPQuantumRACTree
import GSPActualAccess
import QICLean.Channel.KrausMap.KrausCPTP

namespace Nightfall.GSP.QuantumRAC
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open Matrix
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano

noncomputable section

/-- Actual normalized finite density mixture; used to average over the
fibers of independent uniform linear source symbols. -/
def mixDensity {X : Type} [Fintype X] {d : ℕ} (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x,w x=1) (ρ : X → Density d) : Density d where
  mat := ∑ x, (w x : ℂ) • (ρ x).mat
  psd := Matrix.posSemidef_sum Finset.univ fun x _ =>
    (ρ x).psd.smul (Complex.nonneg_iff.mpr ⟨by simpa using hw x,by simp⟩)
  tr := by
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul,Density.tr,smul_eq_mul,mul_one]
    exact_mod_cast hw1

theorem born_mixDensity {X A : Type} [Fintype X] [Fintype A] {d : ℕ}
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x,w x=1)
    (ρ : X → Density d) (E : Measurement A d) (a : A) :
    born (mixDensity w hw hw1 ρ) E a=∑ x,w x*born (ρ x) E a := by
  simp [born,mixDensity,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum,Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul,Complex.mul_re]

/-- The quantum code bound applies directly to microscopic input
states when the designated experiments give a uniform symbol vector.
The conditional ensembles are constructed from the actual encoding. -/
theorem quantum_uniform_image_access {X A : Type} [Fintype X] [Nonempty X]
    [Fintype A] [DecidableEq A] [Nonempty A] {d r : ℕ}
    (hq : 2 ≤ Fintype.card A) (hd : 0 < d)
    (read : X → (Fin r → A))
    (hread : sliceMass read (uniform X)=uniform (Fin r → A))
    (ρ : X → Density d) (E : Fin r → Measurement A d) (ε : ℝ)
    (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,1-∑ x,uniform X x*born (ρ x) (E i) (read x i)≤ε) :
    (r:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε)≤Real.log d := by
  classical
  let w := fun u => conditionalMass read (uniform X) u
  have hn (u : Fin r → A) : sliceMass read (uniform X) u ≠ 0 := by
    rw [hread]
    unfold uniform
    positivity
  have hw0 : ∀ u x, 0 ≤ w u x :=
    fun u => conditional_nonneg read (uniform X) (uniform_nonnegative X) u
  have hw1 : ∀ u,∑ x,w u x=1 := fun u => conditional_total read (uniform X) u (hn u)
  let R := fun u => mixDensity (w u) (hw0 u) (hw1 u) ρ
  apply quantum_product_access hq hd R E ε hε
  intro i
  have hEq : avgReal (fun u => born (R u) (E i) (u i)) =
      ∑ x,uniform X x*born (ρ x) (E i) (read x i) := by
    have h := conditional_expectation_sum read (uniform X)
      (fun x => born (ρ x) (E i) (read x i)) (uniform_nonnegative X)
    rw [hread] at h
    unfold avgReal
    rw [div_eq_mul_inv,mul_comm,Finset.mul_sum]
    unfold uniform at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro u _
    rw [born_mixDensity]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : read x=u
    · rw [hx]
    · simp [w,conditionalMass,hx]
  rw [hEq]
  exact herr i

/-- A POVM with arbitrary finite matrix index, for a history-producing
quantum process whose output register may have arbitrary dimension. -/
structure MatrixMeasurement (A H : Type) [Fintype A] [Fintype H] [DecidableEq H] where
  effect : A → Matrix H H ℂ
  psd : ∀ a,(effect a).PosSemidef
  complement : ∀ a,(1-effect a).PosSemidef
  total : ∑ a,effect a=1

/-- The adjoint of an actual trace-preserving Kraus channel carries
a POVM to a POVM, with exactly the same output probabilities. -/
def pullMeasurement {A H : Type} [Fintype A] [Fintype H] [DecidableEq H]
    {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : Matrix.IsKrausCPTP T) (E : MatrixMeasurement A H) : Measurement A d where
  effect := fun a => Matrix.traceAdjointMap T (E.effect a)
  psd := fun a => hT.isKrausCP.traceAdjointMap.map_posSemidef (E.psd a)
  complement := by
    intro a
    rw [← hT.traceAdjointMap_one,← map_sub]
    exact hT.isKrausCP.traceAdjointMap.map_posSemidef (E.complement a)
  total := by
    rw [← map_sum,E.total,hT.traceAdjointMap_one]

theorem born_pullMeasurement {A H : Type} [Fintype A] [Fintype H] [DecidableEq H]
    {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : Matrix.IsKrausCPTP T) (E : MatrixMeasurement A H)
    (ρ : Density d) (a : A) :
    born ρ (pullMeasurement T hT E) a=(T ρ.mat*E.effect a).trace.re := by
  unfold born pullMeasurement
  rw [Matrix.trace_mul_comm,Matrix.trace_traceAdjointMap_mul,Matrix.trace_mul_comm]

/-- Append an independently prepared density operator and apply the
common history-producing channel. The result is a genuine local POVM
after pulling back the output effects. -/
def localMeasurement {A B H : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Fintype H] [DecidableEq H] {d : ℕ}
    (σ : Matrix B B ℂ) (hσ : σ.PosSemidef) (hσ1 : σ.trace=1)
    (T : Matrix (Fin d × B) (Fin d × B) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : Matrix.IsKrausCPTP T) (E : MatrixMeasurement A H) : Measurement A d :=
  pullMeasurement (T.comp (Matrix.preparationMap σ))
    (Matrix.isKrausCPTP_comp (Matrix.preparationMap_isKrausCPTP σ hσ hσ1) hT) E

theorem localMeasurement_born {A B H : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Fintype H] [DecidableEq H] {d : ℕ}
    (σ : Matrix B B ℂ) (hσ : σ.PosSemidef) (hσ1 : σ.trace=1)
    (T : Matrix (Fin d × B) (Fin d × B) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : Matrix.IsKrausCPTP T) (E : MatrixMeasurement A H)
    (ρ : Density d) (a : A) :
    born ρ (localMeasurement σ hσ hσ1 T hT E) a=
      (T (Matrix.preparationMap σ ρ.mat)*E.effect a).trace.re := by
  exact born_pullMeasurement _ _ _ _ _

/-- Averaging actual measurements over independent side information
does not enlarge the stored Hilbert space. -/
def mixMeasurement {S A : Type} [Fintype S] [Fintype A] {d : ℕ}
    (w : S → ℝ) (hw : ∀ s,0≤w s) (hw1 : ∑ s,w s=1)
    (E : S → Measurement A d) : Measurement A d where
  effect := fun a=>∑ s,(w s:ℂ) • (E s).effect a
  psd := fun a=>Matrix.posSemidef_sum Finset.univ fun s _=>
    (E s).psd a |>.smul (Complex.nonneg_iff.mpr ⟨by simpa using hw s,by simp⟩)
  complement := by
    intro a
    have hs : (∑ s,(w s:ℂ))=1 := by exact_mod_cast hw1
    have h : (1:Matrix (Fin d) (Fin d) ℂ)-(∑ s,(w s:ℂ) • (E s).effect a)=
      ∑ s,(w s:ℂ) • (1-(E s).effect a) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib,←Finset.sum_smul,hs,one_smul]
    rw [h]
    exact Matrix.posSemidef_sum Finset.univ fun s _=>
      (E s).complement a |>.smul (Complex.nonneg_iff.mpr ⟨by simpa using hw s,by simp⟩)
  total := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum,Measurement.total]
    rw [←Finset.sum_smul]
    have hs : (∑ s,(w s:ℂ))=1 := by exact_mod_cast hw1
    rw [hs,one_smul]

theorem born_mixMeasurement {S A : Type} [Fintype S] [Fintype A] {d : ℕ}
    (w : S → ℝ) (hw : ∀ s,0≤w s) (hw1 : ∑ s,w s=1)
    (E : S → Measurement A d) (ρ : Density d) (a : A) :
    born ρ (mixMeasurement w hw hw1 E) a=∑ s,w s*born ρ (E s) a := by
  simp [born,mixMeasurement,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,Complex.mul_re]

/-- The classical affine offset is subtracted by an output permutation
of the POVM, rather than assumed to be absent. -/
def relabelMeasurement {A : Type} [Fintype A] {d : ℕ} (e : A ≃ A)
    (E : Measurement A d) : Measurement A d where
  effect := fun a => E.effect (e a)
  psd := fun a => E.psd (e a)
  complement := fun a => E.complement (e a)
  total := (Equiv.sum_comp e E.effect).trans E.total

/-- Product quantum initialization, arbitrary common history channel
for each experiment, and independent ancillary inputs. This is the
actual operational reduction used in §4.4. -/
theorem quantum_product_plant_access {X A S B H : Type}
    [Fintype X] [Nonempty X] [Fintype A] [DecidableEq A] [Nonempty A]
    [AddGroup A] [Fintype S] [Fintype B] [DecidableEq B]
    [Fintype H] [DecidableEq H] {d r : ℕ}
    (hq : 2≤Fintype.card A) (hd : 0<d)
    (read : X → Fin r → A)
    (hread : sliceMass read (uniform X)=uniform (Fin r → A))
    (ρ : X → Density d) (w : S → ℝ) (hw : ∀ s,0≤w s) (hw1 : ∑ s,w s=1)
    (σ : S → Matrix B B ℂ) (hσ : ∀ s,(σ s).PosSemidef) (hσ1 : ∀ s,(σ s).trace=1)
    (T : Fin r → Matrix (Fin d × B) (Fin d × B) ℂ →ₗ[ℂ] Matrix H H ℂ)
    (hT : ∀ i,Matrix.IsKrausCPTP (T i))
    (E : Fin r → MatrixMeasurement A H) (off : S → Fin r → A)
    (ε : ℝ) (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,1-∑ x,uniform X x*(∑ s,w s*
      ((T i (Matrix.preparationMap (σ s) (ρ x).mat)) *
        (E i).effect (read x i+off s i)).trace.re)≤ε) :
    (r:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε)≤Real.log d := by
  let M : Fin r → Measurement A d := fun i=>mixMeasurement w hw hw1
    (fun s=>relabelMeasurement (Equiv.addRight (off s i))
      (localMeasurement (σ s) (hσ s) (hσ1 s) (T i) (hT i) (E i)))
  apply quantum_uniform_image_access hq hd read hread ρ M ε hε
  intro i
  have he (x : X) : born (ρ x) (M i) (read x i)=
      ∑ s,w s*((T i (Matrix.preparationMap (σ s) (ρ x).mat)) *
        (E i).effect (read x i+off s i)).trace.re := by
    unfold M
    rw [born_mixMeasurement]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    change born (ρ x) (localMeasurement (σ s) (hσ s) (hσ1 s) (T i) (hT i) (E i))
      (read x i+off s i)=_
    exact localMeasurement_born _ _ _ _ _ _ _ _
  simp_rw [he]
  exact herr i

end
end Nightfall.GSP.QuantumRAC
