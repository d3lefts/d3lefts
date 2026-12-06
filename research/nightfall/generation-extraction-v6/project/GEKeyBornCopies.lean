import GEFaithfulTensorCopies

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped ComplexOrder Kronecker
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {K : Type} [Fintype K] [DecidableEq K]

def splitSiteEquiv (n : ℕ) : Paired I J (n+1) ≃ (I × J) × Paired I J n :=
  Equiv.ofBijective splitSite ⟨splitSite_injective n, by
    intro z
    refine ⟨(Fin.cases z.1.1 z.2.1, Fin.cases z.1.2 z.2.2), ?_⟩
    apply Prod.ext
    · ext <;> simp [splitSite]
    · apply Prod.ext <;> funext j <;> simp [splitSite]⟩

theorem tensor_copies_trace_one (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : ρ.trace = 1) (n : ℕ) : (tensorCopies ρ n).trace = 1 := by
  induction n with
  | zero =>
      haveI : Unique (Fin 0 → I) := inferInstance
      haveI : Unique (Fin 0 → J) := inferInstance
      simp [tensorCopies]
  | succ n ih =>
      let Z := ρ ⊗ₖ tensorCopies ρ n
      have h : (tensorCopies ρ (n+1)).trace = Z.trace := by
        exact (splitSiteEquiv (I:=I) (J:=J) n).sum_comp (fun x => Z x x)
      rw [h]
      simp [Z, Matrix.trace_kronecker, hρ, ih]

def keyCoarsening {D : Type*} [Fintype D] [DecidableEq D]
    (E : K → Matrix D D ℂ) (S : Finset K) : Matrix D D ℂ :=
  ∑ k ∈ S, E k

theorem key_coarsening_positive {D : Type*} [Fintype D] [DecidableEq D]
    (E : K → Matrix D D ℂ) (hE : ∀ k, (E k).PosSemidef)
    (hT : ∑ k, E k = 1) (S : Finset K) :
    (keyCoarsening E S).PosSemidef ∧ (1 - keyCoarsening E S).PosSemidef := by
  classical
  constructor
  · exact Matrix.posSemidef_sum S (fun k _ => hE k)
  · have hs := Finset.sum_add_sum_compl S E
    rw [hT] at hs
    have he : 1 - keyCoarsening E S = ∑ k ∈ Sᶜ, E k := by
      unfold keyCoarsening
      rw [← hs]
      abel
    rw [he]
    exact Matrix.posSemidef_sum Sᶜ (fun k _ => hE k)

theorem key_coarsening_eq_indicator {D : Type*} [Fintype D] [DecidableEq D]
    (E : K → Matrix D D ℂ) (S : Finset K) :
    keyCoarsening E S = ∑ k, if k ∈ S then E k else 0 := by
  classical
  have hs : Finset.univ.filter (fun k => k ∈ S) = S := by
    ext k
    simp
  calc
    keyCoarsening E S = ∑ k ∈ Finset.univ.filter (fun k => k ∈ S), E k := by
      rw [keyCoarsening, hs]
    _ = ∑ k, if k ∈ S then E k else 0 := by rw [Finset.sum_filter]
end
end Nightfall.GEv6.FullRank
