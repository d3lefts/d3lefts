import GESlowLeakSeparatorRule
import GESlowLeakHeatBathSource

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Any estimate depending only on a fixed finite set is implemented by
exactly that many original coordinate reads, followed by a constant leaf. -/
theorem static_subset_read_policy (U : Finset I) (base : I → A)
    (F : (I → A) → ℝ)
    (hF : ∀ x y, (∀ i ∈ U,x i = y i) → F x=F y) :
    ∃ r : ReadTree I A, Fits U.card r ∧
      ∀ x, evalRead (fun i (y : I → A) => y i) x r = F x := by
  classical
  let e := Fintype.equivFin (↥U)
  let pos : Fin (Fintype.card (↥U)) → I := fun j => (e.symm j).val
  let unpack (z : Fin (Fintype.card (↥U)) → A) : I → A :=
    fun i => if h : i ∈ U then z (e ⟨i,h⟩) else base i
  let next : (Fin (Fintype.card (↥U)) → A) → ReadTree I A :=
    fun z => .stop (F (unpack z))
  let r := readSeparator (Fintype.card (↥U)) pos next
  refine ⟨r,?_ ,?_⟩
  · have ht := read_separator_fits (Fintype.card (↥U)) pos next 0
      (fun z => by change True; trivial)
    simpa [r] using ht
  · intro x
    change evalRead _ x (readSeparator _ pos next) = F x
    rw [read_separator_eval]
    change F (unpack (fun j => x (pos j))) = F x
    apply hF
    intro i hi
    simp [unpack,hi,pos]

/-- Executing a kept polynomial and adding its known mean remainder
incurs exactly the original-law variance of the remainder. -/
theorem static_subset_centered_risk (U : Finset I)
    (p F K : (I → Bool) → ℝ)
    (hK : ∀ x y, (∀ i ∈ U,x i=y i) → K x=K y) :
    ∃ r : ReadTree I Bool, Fits U.card r ∧
      treeLoss (fun i x => x i) F p r =
        HeatBath.sourceVariance p (fun x => F x-K x) := by
  have hd (x y : I → Bool) (h : ∀ i ∈ U,x i=y i) :
      K x + HeatBath.sourceMean p (fun z => F z-K z) =
      K y + HeatBath.sourceMean p (fun z => F z-K z) := by rw [hK x y h]
  obtain ⟨r,hr,he⟩ := static_subset_read_policy U (fun _ => false) _ hd
  refine ⟨r,hr,?_⟩
  rw [treeLoss_eq_original_mse]
  unfold HeatBath.sourceVariance
  apply sum_congr rfl
  intro x _
  rw [he x]
  ring

end
end Nightfall.GEv6
