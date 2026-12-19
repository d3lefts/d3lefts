import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open ArithmeticFunction
open scoped ArithmeticFunction BigOperators
namespace Nightfall.PrimeZeta

/-- Absolutely summable exponent convolution collapses under Möbius weights.
This reindexing is the arithmetic step of the initial-domain identity. -/
theorem tsum_mobius_exponent_cancel (g : ℕ+ → ℂ)
    (hs : Summable (fun x : ℕ+ × ℕ+ => (moebius x.1.val : ℂ) * g (x.1*x.2))) :
    (∑' m : ℕ+, ∑' k : ℕ+, (moebius m.val : ℂ) * g (m*k)) = g 1 := by
  classical
  let F : ℕ+ × ℕ+ → ℂ := fun x => (moebius x.1.val : ℂ) * g (x.1*x.2)
  let e := sigmaAntidiagonalEquivProd
  have hF : Summable (F ∘ e) := e.summable_iff.mpr hs
  rw [← hs.tsum_prod]
  change ∑' x, F x = _
  rw [← e.tsum_eq F]
  change ∑' c, (F ∘ e) c = _
  rw [hF.tsum_sigma]
  have hrow (n : ℕ+) :
      (∑' x : Nat.divisorsAntidiagonal n.val, (F ∘ e) ⟨n,x⟩) =
        if n = 1 then g 1 else 0 := by
    have hrow' :
        (∑' x : Nat.divisorsAntidiagonal n.val, (F ∘ e) ⟨n,x⟩) =
        (∑ d ∈ n.val.divisors, (moebius d : ℂ)) * g n := by
      rw [tsum_fintype]
      have hterm (x : Nat.divisorsAntidiagonal n.val) :
          (F ∘ e) ⟨n,x⟩ = (moebius x.val.1 : ℂ) * g n := by
        dsimp [F, e, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors]
        have h := (Nat.mem_divisorsAntidiagonal.mp x.property).1
        congr 2
        exact PNat.coe_injective h
      simp_rw [hterm]
      rw [Finset.univ_eq_attach, (Nat.divisorsAntidiagonal n.val).sum_attach (fun x : ℕ × ℕ => (moebius x.1 : ℂ) * g n), Nat.sum_divisorsAntidiagonal (fun x _ => (moebius x : ℂ) * g n), Finset.sum_mul]
    rw [hrow']
    have heq : ∑ d ∈ n.val.divisors, (moebius d : ℂ) = (1 : ArithmeticFunction ℂ) n.val := by
      simpa only [coe_moebius_mul_coe_zeta, intCoe_apply] using (coe_mul_zeta_apply (f := (moebius : ArithmeticFunction ℂ)) (x := n.val)).symm
    rw [heq]
    by_cases hn : n = 1
    · subst n; simp
    · have hne : n.val ≠ 1 := fun h => hn (PNat.coe_injective h)
      simp [hn,hne,ArithmeticFunction.one_apply]
  simp_rw [hrow]
  rw [tsum_eq_single 1]
  · simp
  · intro n hn
    simp [hn]

#print axioms tsum_mobius_exponent_cancel
end Nightfall.PrimeZeta
