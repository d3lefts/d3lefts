import ActualResidue
import PrimePowerExpansion
import MobiusCancellation
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open Complex ArithmeticFunction
open scoped ArithmeticFunction
namespace Nightfall.PrimeZeta

private noncomputable def qp (s : ℂ) (p : Nat.Primes) : ℂ := (p.val : ℂ)^(-s)
private noncomputable def baseTerm (s : ℂ) (p : Nat.Primes) (k : ℕ+) : ℂ :=
  log (p.val : ℂ) * qp s p ^ k.val

private theorem baseTerm_eq (s : ℂ) (p : Nat.Primes) (k : ℕ+) :
    baseTerm s p k = log (p.val : ℂ) / (p.val : ℂ)^(k.val * s) := by
  rw [baseTerm, qp, ← cpow_mul_nat, mul_comm (-s), mul_neg, cpow_neg, div_eq_mul_inv]

private theorem geom_qp (s : ℂ) (hs : 1 < s.re) (p : Nat.Primes) :
    ‖qp s p‖ ≤ (1/2 : ℝ) := by
  rw [qp, norm_natCast_cpow_of_pos p.property.pos, neg_re]
  calc
    _ ≤ (p.val : ℝ)^(-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_lt.le) (by linarith)
    _ ≤ _ := by
      rw [Real.rpow_neg_one, one_div, inv_le_inv₀ (by exact_mod_cast p.property.pos) (by norm_num : 0 < (2:ℝ))]
      exact_mod_cast p.property.two_le

private noncomputable def tripleTerm (s : ℂ) (x : Nat.Primes × (ℕ+ × ℕ+)) : ℂ :=
  (moebius x.2.1.val : ℂ) * baseTerm s x.1 (x.2.1*x.2.2)

private theorem triple_summable (s : ℂ) (hs : 1 < s.re) : Summable (tripleTerm s) := by
  let b (p : Nat.Primes) := ‖log (p.val : ℂ) * qp s p‖
  have hb : Summable b := by
    simpa [b, qp] using (summable_norm_iff.mpr (hasSum_primeSeries_deriv s hs).summable)
  let q (n : ℕ+) := (1/2:ℝ)^n.natPred
  have hq : Summable q := by
    exact Equiv.pnatEquivNat.summable_iff.mpr
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))
  have hqq : Summable (fun x : ℕ+ × ℕ+ => q x.1 * q x.2) :=
    hq.mul_of_nonneg hq (fun _ => by dsimp [q]; positivity) (fun _ => by dsimp [q]; positivity)
  apply (hb.mul_of_nonneg hqq (fun _ => norm_nonneg _) (fun _ => by dsimp [q]; positivity)).of_norm_bounded
  rintro ⟨p,m,k⟩
  have hμ : ‖(moebius m.val : ℂ)‖ ≤ 1 := by
    simpa using (show (|(moebius m.val : ℤ)| : ℝ) ≤ 1 by exact_mod_cast abs_moebius_le_one)
  have hm : m.val = m.natPred+1 := (congrArg PNat.val (PNat.succPNat_natPred m)).symm
  have hk : k.val = k.natPred+1 := (congrArg PNat.val (PNat.succPNat_natPred k)).symm
  have hex : m.natPred+k.natPred ≤ m.val*k.val-1 := by
    rw [hm,hk]
    rw [Nat.add_mul, Nat.mul_add]
    omega
  have hpos : 1 ≤ m.val*k.val := Nat.mul_pos m.property k.property
  have hpow : ‖qp s p‖^(m.val*k.val) ≤
      ‖qp s p‖ * (1/2:ℝ)^(m.natPred+k.natPred) := by
    calc
      _ = ‖qp s p‖ * ‖qp s p‖^(m.val*k.val-1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _) (geom_qp s hs p) _).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hex)
  simp only [tripleTerm, baseTerm, norm_mul, norm_pow, PNat.mul_coe]
  change ‖(moebius m.val : ℂ)‖ *
      (‖log (p.val : ℂ)‖ * ‖qp s p‖^(m.val*k.val)) ≤ b p * (q m * q k)
  calc
    _ ≤ 1 * (‖log (p.val : ℂ)‖ * (‖qp s p‖ * (1/2:ℝ)^(m.natPred+k.natPred))) :=
      mul_le_mul hμ (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (by positivity) zero_le_one
    _ = _ := by rw [pow_add, show b p = _ by exact norm_mul ..]; dsimp [q]; ring

/-- The right-half-plane identity joining the initial prime series to
the exact meromorphic logarithmic-derivative series. -/
theorem deriv_primeSeries_eq_mobiusLogDerivSeries (s : ℂ) (hs : 1 < s.re) :
    deriv primeSeries s = mobiusLogDerivSeries s := by
  let F := tripleTerm s
  have hF : Summable F := triple_summable s hs
  have hL : (∑' p : Nat.Primes, baseTerm s p 1) = -deriv primeSeries s := by
    have h := (hasSum_primeSeries_deriv s hs).neg.tsum_eq
    simpa [baseTerm, qp] using h
  have hrows : ∀ p, (∑' m : ℕ+, ∑' k : ℕ+, (moebius m.val : ℂ) * baseTerm s p (m*k)) =
      baseTerm s p 1 := by
    intro p
    exact tsum_mobius_exponent_cancel (baseTerm s p) (hF.prod_factor p)
  have hsum1 : (∑' x, F x) = -deriv primeSeries s := by
    rw [hF.tsum_prod]
    calc
      _ = ∑' p : Nat.Primes, baseTerm s p 1 := by
        apply tsum_congr
        intro p
        exact (hF.prod_factor p).tsum_prod.trans (hrows p)
      _ = _ := hL
  have hzsum := mobiusLogDeriv_tail_summable (show 0 < (1:ℝ) by norm_num) 2 (by norm_num) s hs
  have hsum2 : (∑' x, F x) = -mobiusLogDerivSeries s := by
    let E : (ℕ+ × (Nat.Primes × ℕ+)) ≃ (Nat.Primes × (ℕ+ × ℕ+)) :=
      (Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodComm _ _).prodCongr (Equiv.refl _)) |>.trans (Equiv.prodAssoc _ _ _)
    have hFE : Summable (F ∘ E) := E.summable_iff.mpr hF
    rw [← E.tsum_eq F]
    change ∑' x, (F ∘ E) x = _
    rw [hFE.tsum_prod]
    have hm (m : ℕ+) : (∑' x : Nat.Primes × ℕ+, (F ∘ E) (m,x)) =
        -mobiusLogDeriv m.val s := by
      let r : ℂ := (m.val : ℂ)*s
      have hr : 1 < r.re := by
        have hm1 : (1 : ℝ) ≤ m.val := by exact_mod_cast m.property
        simp only [r, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
        nlinarith [mul_nonneg (show 0 ≤ (m.val:ℝ)-1 by linarith) (show 0 ≤ s.re-1 by linarith)]
      let J : (Nat.Primes × ℕ) ≃ (Nat.Primes × ℕ+) :=
        (Equiv.refl _).prodCongr Equiv.pnatEquivNat.symm
      have hterm (x : Nat.Primes × ℕ) :
          (F ∘ E) (m,J x) = (moebius m.val : ℂ) * primePowerTerm r x := by
        rcases x with ⟨p,k⟩
        change (moebius m.val : ℂ) * baseTerm s p (m * (Nat.succPNat k)) = _
        rw [baseTerm_eq, primePowerTerm]
        simp only [PNat.mul_coe, Nat.succPNat_coe, Nat.cast_mul]
        dsimp [r]
        ring_nf
      rw [← J.tsum_eq (fun x => (F ∘ E) (m,x))]
      simp_rw [hterm, tsum_mul_left, (hasSum_primePowerTerm r hr).tsum_eq, mobiusLogDeriv, mul_neg]
      rfl
    simp_rw [hm, tsum_neg, mobiusLogDerivSeries]
    congr 1
    simpa [mobiusLogDeriv] using (tsum_zero_pnat_eq_tsum_nat hzsum)
  exact neg_injective (hsum1.symm.trans hsum2)

#print axioms deriv_primeSeries_eq_mobiusLogDerivSeries
end Nightfall.PrimeZeta
