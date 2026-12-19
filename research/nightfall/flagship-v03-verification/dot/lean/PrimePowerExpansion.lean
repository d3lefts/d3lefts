import PrimeDerivative
import LogDerivTail

open Complex ArithmeticFunction
open scoped ArithmeticFunction
namespace Nightfall.PrimeZeta

noncomputable def primePowerTerm (s : ℂ) (pk : Nat.Primes × ℕ) : ℂ :=
  Complex.log (pk.1.val : ℂ) / (pk.1.val : ℂ)^((pk.2 + 1 : ℕ) * s)

theorem primePowerTerm_eq_mangoldtTerm (s : ℂ) (pk : Nat.Primes × ℕ) :
    primePowerTerm s pk = mangoldtTerm s (Nat.Primes.prodNatEquiv pk).val := by
  rcases pk with ⟨p,k⟩
  have hn : p.val^(k+1) ≠ 0 := pow_ne_zero _ p.property.ne_zero
  rw [primePowerTerm, mangoldtTerm, Nat.Primes.coe_prodNatEquiv_apply, LSeries.term_of_ne_zero hn,
    vonMangoldt_apply_pow (Nat.succ_ne_zero _), vonMangoldt_apply_prime p.property,
    Complex.ofReal_log (by positivity), Complex.natCast_cpow_natCast_mul]
  simp

theorem hasSum_primePowerTerm (s : ℂ) (hs : 1 < s.re) :
    HasSum (primePowerTerm s) (-logDeriv riemannZeta s) := by
  have hM : Summable (mangoldtTerm s) := LSeriesSummable_vonMangoldt hs
  have hb : ∑' j : ℕ, mangoldtTerm s j = -logDeriv riemannZeta s := by
    rw [logDeriv_apply, ← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    rfl
  have hf : ({n : ℕ | IsPrimePow n}).indicator (mangoldtTerm s) = mangoldtTerm s := by
    ext n
    by_cases hn : IsPrimePow n
    · simp [hn]
    · have hzero : mangoldtTerm s n = 0 := by
        simp [mangoldtTerm, LSeries.term, vonMangoldt_apply, hn]
      simp [hn, hzero]
  have ht : HasSum (fun j : {n : ℕ // IsPrimePow n} => mangoldtTerm s j.val)
      (-logDeriv riemannZeta s) := by
    have hsub := hM.subtype (fun n => IsPrimePow n)
    have eq : (∑' j : {n : ℕ // IsPrimePow n}, mangoldtTerm s j.val) =
        -logDeriv riemannZeta s :=
      (tsum_subtype {n : ℕ | IsPrimePow n} (mangoldtTerm s)).trans (by rw [hf,hb])
    exact eq ▸ hsub.hasSum
  have h' := (Nat.Primes.prodNatEquiv.hasSum_iff).mpr ht
  exact h'.congr_fun (fun jk => (primePowerTerm_eq_mangoldtTerm s jk))

#print axioms hasSum_primePowerTerm
end Nightfall.PrimeZeta
