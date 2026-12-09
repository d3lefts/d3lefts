import Mathlib

namespace Nightfall.GEv6.InjectionLaw
open Finset Polynomial
noncomputable section
variable {T : Type} [DecidableEq T]

/-- A bounded polynomial on a finite grid containing zero has its
difference controlled by the Lagrange basis omitting the zero term.
The theorem derives the coefficient representation by interpolation;
no interpolation equality is supplied by the caller. -/
theorem lagrange_difference_bound (s : Finset T) (node : T → ℝ) (i₀ : T)
    (h0 : i₀ ∈ s) (hn0 : node i₀=0) (hn : Set.InjOn node s)
    (p : Polynomial ℝ) (hp : p.natDegree<s.card)
    (hv : ∀ i ∈ s,0≤p.eval (node i) ∧ p.eval (node i)≤1) (x : ℝ) :
    |p.eval x-p.eval 0|≤∑ i∈s.erase i₀, |(Lagrange.basis s node i).eval x| := by
  let q := p-C (p.eval 0)
  have hqN : q.natDegree≤p.natDegree :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hqD : q.degree < (s.card : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hqN.trans_lt hp))
  have hqi := Lagrange.eq_interpolate (f:=q) hn hqD
  have he : q.eval x = ∑ i∈s, q.eval (node i)*(Lagrange.basis s node i).eval x := by
    have h := congrArg (Polynomial.eval x) hqi
    rw [Lagrange.interpolate_apply] at h
    calc
      _ = eval x (∑ i ∈ s, C (eval (node i) q) * Lagrange.basis s node i) := h
      _ = _ := by
        change (Polynomial.evalRingHom x) (∑ i ∈ s, C (eval (node i) q) * Lagrange.basis s node i) = _
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        rw [map_mul]
        change (C (eval (node i) q)).eval x * (Lagrange.basis s node i).eval x = _
        rw [Polynomial.eval_C]
  have hz : q.eval (node i₀)=0 := by simp [q,hn0]
  have he' : q.eval x = ∑ i∈s.erase i₀, q.eval (node i)*(Lagrange.basis s node i).eval x := by
    rw [he]
    symm
    apply sum_subset (erase_subset _ _)
    intro i hi hn'
    have hi₀ : i=i₀ := by
      by_contra hh
      exact hn' (mem_erase.mpr ⟨hh,hi⟩)
    subst i
    rw [hz,zero_mul]
  have hp0 : 0≤p.eval 0 ∧ p.eval 0≤1 := by simpa only [hn0] using hv _ h0
  have habs (i : T) (hi : i∈s) : |q.eval (node i)|≤1 := by
    simp only [q,Polynomial.eval_sub,Polynomial.eval_C]
    rw [abs_le]
    have hi' := hv i hi
    constructor <;> linarith [hi'.1,hi'.2,hp0.1,hp0.2]
  have hval : q.eval x = p.eval x-p.eval 0 := by simp [q]
  rw [← hval,he']
  calc
    _ ≤ ∑ i∈s.erase i₀, |q.eval (node i)*(Lagrange.basis s node i).eval x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (habs i (mem_of_mem_erase hi)) (abs_nonneg ((Lagrange.basis s node i).eval x))

end
end Nightfall.GEv6.InjectionLaw
