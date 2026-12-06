import GEKeyGeneralEndpoint

namespace Nightfall.GEv6.FullRank
open Matrix Filter Finset Nightfall.GEv6
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

/-- Local measurements after all local operations have been combined
into the corresponding finite-outcome POVM, with no communication. -/
structure QuantumKeyProtocol (I J : Type*) [DecidableEq I] [DecidableEq J] where
  alphabet : ℕ → Type
  finiteAlphabet : ∀ n, Fintype (alphabet n)
  decidableAlphabet : ∀ n, DecidableEq (alphabet n)
  leftEffect : ∀ n, alphabet n → Sq (Fin n → I)
  rightEffect : ∀ n, alphabet n → Sq (Fin n → J)
  leftPositive : ∀ n k, letI := finiteAlphabet n
    (leftEffect n k).PosSemidef
  rightPositive : ∀ n k, letI := finiteAlphabet n
    (rightEffect n k).PosSemidef
  leftTotal : ∀ n, letI := finiteAlphabet n
    ∑ k, leftEffect n k = 1
  rightTotal : ∀ n, letI := finiteAlphabet n
    ∑ k, rightEffect n k = 1

def QuantumKeyProtocol.Achieves (P : QuantumKeyProtocol I J)
    (ρ : Sq (I × J)) (r : ℝ) : Prop := by
  letI : ∀ n, Fintype (P.alphabet n) := P.finiteAlphabet
  letI : ∀ n, DecidableEq (P.alphabet n) := P.decidableAlphabet
  let q := fun n => bornKeyLaw (tensorCopies ρ n) (P.leftEffect n) (P.rightEffect n)
  exact (∃ b > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    (Fintype.card (P.alphabet n) : ℝ) ≤ (2:ℝ)^(b*n)) ∧
    r ≤ Filter.liminf (fun n : ℕ =>
      (entropy (leftKeyLaw (q n)) / Real.log 2) / (n:ℝ)) atTop ∧
    Tendsto (fun n => keyMismatch (q n)) atTop (nhds 0)

def quantumGKCapacity (ρ : Sq (I × J)) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ P : QuantumKeyProtocol I J, P.Achieves ρ r})

/-- Proposition 6.3, including nonfaithful input states. -/
theorem quantum_gk_capacity_zero_of_subunit_maxcorr
    (ρ : Sq (I × J)) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hm : quantumMaximalCorrelation ρ < 1) : quantumGKCapacity ρ = 0 := by
  have hu : ∀ r ∈ insert 0 {r : ℝ | ∃ P : QuantumKeyProtocol I J, P.Achieves ρ r}, r ≤ 0 := by
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact le_rfl
    obtain ⟨P,hP⟩ := hr
    letI : ∀ n, Fintype (P.alphabet n) := P.finiteAlphabet
    letI : ∀ n, DecidableEq (P.alphabet n) := P.decidableAlphabet
    obtain ⟨⟨b,hb,hs⟩,ha,he⟩ := hP
    by_contra! hp
    exact psd_no_positive_key_rate_of_subunit_maxcorr ρ hρ ht hm
      P.alphabet P.leftEffect P.rightEffect P.leftPositive P.rightPositive
      P.leftTotal P.rightTotal r b hp hb hs ha he
  have hB : BddAbove (insert 0 {r : ℝ | ∃ P : QuantumKeyProtocol I J, P.Achieves ρ r}) :=
    ⟨0, hu⟩
  exact le_antisymm (csSup_le ⟨0,Set.mem_insert _ _⟩ hu)
    (le_csSup hB (Set.mem_insert _ _))

theorem full_rank_quantum_gk_capacity_zero (ρ : Sq (I × J))
    (hρ : ρ.PosDef) (ht : ρ.trace = 1) : quantumGKCapacity ρ = 0 :=
  quantum_gk_capacity_zero_of_subunit_maxcorr ρ hρ.posSemidef ht
    (full_rank_quantum_maximal_correlation_lt_one ρ hρ ht)

end
end Nightfall.GEv6.FullRank
