import GEFaithfulCorrelationCompact

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.Elementwise
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

theorem localLeft_norm_trace (ρ : Sq (I × J)) (X : Sq I) :
    tracePair ρ (localLeft (J:=J) X) (localLeft (J:=J) X) =
      (ρ * ((X.conjTranspose * X) ⊗ₖ (1 : Sq J))).trace := by
  simp only [tracePair, localLeft, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul]

theorem localRight_norm_trace (ρ : Sq (I × J)) (Y : Sq J) :
    tracePair ρ (localRight (I:=I) Y) (localRight (I:=I) Y) =
      (ρ * ((1 : Sq I) ⊗ₖ (Y.conjTranspose * Y))).trace := by
  simp only [tracePair, localRight, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul]

theorem local_cross_trace (ρ : Sq (I × J)) (X : Sq I) (Y : Sq J) :
    tracePair ρ (localLeft (J:=J) X) (localRight (I:=I) Y) =
      (ρ * (X.conjTranspose ⊗ₖ Y)).trace := by
  simp only [tracePair, localLeft, localRight, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

theorem faithful_local_correlation_norm_lt
    (ρ : Sq (I × J)) (hr : ρ.PosDef) (ht : ρ.trace = 1) (X : Sq I) (Y : Sq J)
    (hm : (ρ * localLeft (J:=J) X).trace = 0)
    (hX : (tracePair ρ (localLeft (J:=J) X) (localLeft (J:=J) X)).re = 1)
    (hY : (tracePair ρ (localRight (I:=I) Y) (localRight (I:=I) Y)).re = 1) :
    ‖tracePair ρ (localLeft (J:=J) X) (localRight (I:=I) Y)‖ < 1 := by
  let A := localLeft (J:=J) X
  let B := localRight (I:=I) Y
  obtain ⟨c,hc,he⟩ := exists_unit_phase (tracePair ρ A B)
  have hcy : localRight (I:=I) (c • Y) = c • B := Matrix.kronecker_smul c (1 : Sq I) Y
  have hrot : tracePair ρ A (c • B) = c * tracePair ρ A B := by
    simpa using trace_pair_smul ρ A B 1 c
  have hnX : tracePair ρ A A = 1 := by
    rw [← trace_pair_real ρ A hr.isHermitian, show (tracePair ρ A A).re = 1 from hX] <;> norm_num
  have hnY : tracePair ρ B B = 1 := by
    rw [← trace_pair_real ρ B hr.isHermitian, show (tracePair ρ B B).re = 1 from hY] <;> norm_num
  have hny : tracePair ρ (localRight (I:=I) (c • Y)) (localRight (I:=I) (c • Y)) = 1 := by
    rw [hcy, trace_pair_smul, hc, hnY, one_mul]
  have h := faithful_local_trace_correlation_lt ρ hr ht X (c • Y) hm
    ((localLeft_norm_trace ρ X).symm.trans hnX)
    ((localRight_norm_trace ρ (c • Y)).symm.trans hny)
  rw [← local_cross_trace, hcy, hrot, he] at h
  simpa using h

/-- A single strict subunit bound applies to the entire actual family
of centered, variance-normalized local operators. The proof takes its
maximum on a larger compact feasible set, with only left centered. -/
theorem manuscript_faithful_maximal_correlation_lt_one
    (ρ : Sq (I × J)) (hr : ρ.PosDef) (ht : ρ.trace = 1) :
    ∃ m : ℝ, m < 1 ∧ ∀ (X : Sq I) (Y : Sq J),
      (ρ * (X ⊗ₖ (1 : Sq J))).trace = 0 →
      (ρ * ((X.conjTranspose * X) ⊗ₖ (1 : Sq J))).trace = 1 →
      (ρ * ((1 : Sq I) ⊗ₖ (Y.conjTranspose * Y))).trace = 1 →
      ‖(ρ * (X.conjTranspose ⊗ₖ Y)).trace‖ ≤ m := by
  let Sx : Set (Sq I) := {x |
    (tracePair ρ (localLeft (J:=J) x) (localLeft (J:=J) x)).re = 1}
  let Sy : Set (Sq J) := {y |
    (tracePair ρ (localRight (I:=I) y) (localRight (I:=I) y)).re = 1}
  let P : Set (Sq I) := {x | (ρ * localLeft (J:=J) x).trace = 0}
  let left : Sq I → Sq (I × J) := localLeft
  let right : Sq J → Sq (I × J) := localRight
  let pair : Sq (I × J) × Sq (I × J) → ℂ := fun z => tracePair ρ z.1 z.2
  have hleft : Continuous left := continuous_localLeft
  have hright : Continuous right := continuous_localRight
  have hpair : Continuous pair := continuous_trace_pair ρ
  have hP : IsClosed P := by
    apply isClosed_eq _ continuous_const
    let center : Sq I → Sq (I × J) × Sq (I × J) := fun x => (1, left x)
    have hc : Continuous center := continuous_const.prodMk hleft
    have h : Continuous (pair ∘ center) := hpair.comp hc
    have heq : pair ∘ center = (fun y : Sq I => (ρ * localLeft (J:=J) y).trace) := by
      funext y
      change (ρ * ((1 : Sq (I × J)).conjTranspose * left y)).trace =
        (ρ * localLeft (J:=J) y).trace
      simp only [Matrix.conjTranspose_one, one_mul, left]
    exact heq ▸ h
  have hSx : IsCompact Sx := local_left_energy_compact ρ hr
  have hSy : IsCompact Sy := local_right_energy_compact ρ hr
  have hK : IsCompact ((Sx ∩ P) ×ˢ Sy) := (hSx.inter_right hP).prod hSy
  let arg : Sq I × Sq J → Sq (I × J) × Sq (I × J) :=
    fun z => (left z.1, right z.2)
  let f : Sq I × Sq J → ℝ :=
    fun z => ‖tracePair ρ (localLeft (J:=J) z.1) (localRight (I:=I) z.2)‖
  have harg : Continuous arg := (hleft.comp continuous_fst).prodMk (hright.comp continuous_snd)
  have hf : Continuous f := by
    change Continuous (fun z => ‖(pair ∘ arg) z‖)
    exact (hpair.comp harg).norm
  obtain ⟨m,hm,hbound⟩ := continuous_compact_strict_uniform _ hK f hf (by
    rintro ⟨x,y⟩ ⟨⟨hx,hx₀⟩,hy⟩
    exact faithful_local_correlation_norm_lt ρ hr ht x y hx₀ hx hy)
  refine ⟨m,hm,?_⟩
  intro x y hx hxx hyy
  have a : x ∈ Sx := by
    change (tracePair ρ (localLeft (J:=J) x) (localLeft (J:=J) x)).re = 1
    rw [localLeft_norm_trace, hxx] <;> norm_num
  have b : y ∈ Sy := by
    change (tracePair ρ (localRight (I:=I) y) (localRight (I:=I) y)).re = 1
    rw [localRight_norm_trace, hyy] <;> norm_num
  have h := hbound (x,y) ⟨⟨a,hx⟩,b⟩
  simpa only [f, local_cross_trace] using h

/-- Actual observable values in the defining optimization for quantum
maximal correlation. Both local observables are centered and normalized. -/
def maximalCorrelationValues (ρ : Sq (I × J)) : Set ℝ :=
  {u | ∃ (X : Sq I) (Y : Sq J),
    (ρ * (X ⊗ₖ (1 : Sq J))).trace = 0 ∧
    (ρ * ((1 : Sq I) ⊗ₖ Y)).trace = 0 ∧
    (ρ * ((X.conjTranspose * X) ⊗ₖ (1 : Sq J))).trace = 1 ∧
    (ρ * ((1 : Sq I) ⊗ₖ (Y.conjTranspose * Y))).trace = 1 ∧
    u = ‖(ρ * (X.conjTranspose ⊗ₖ Y)).trace‖}

/-- The supremum formulation agrees with a nonempty attained maximum;
including zero gives value zero for a trivial local observable space. -/
def quantumMaximalCorrelation (ρ : Sq (I × J)) : ℝ :=
  sSup (insert 0 (maximalCorrelationValues ρ))

/-- Proposition 6.2, with maximal correlation defined by the stated
centered, normalized local-operator optimization. -/
theorem full_rank_quantum_maximal_correlation_lt_one
    (ρ : Sq (I × J)) (hr : ρ.PosDef) (ht : ρ.trace = 1) :
    quantumMaximalCorrelation ρ < 1 := by
  obtain ⟨m, hm, hbound⟩ := manuscript_faithful_maximal_correlation_lt_one ρ hr ht
  have h : quantumMaximalCorrelation ρ ≤ max 0 m := by
    unfold quantumMaximalCorrelation
    apply csSup_le ⟨0, by simp⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact le_max_left _ _
    · obtain ⟨X,Y,hX,_,hnX,hnY,rfl⟩ := hx
      exact (hbound X Y hX hnX hnY).trans (le_max_right _ _)
  exact h.trans_lt (max_lt (by norm_num) hm)

end
end Nightfall.GEv6.FullRank
