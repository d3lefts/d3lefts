import GEMixDecodedJointLaw

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype W]

def decodedAcceptance (ℓ : ι → V) (S : Finset ι) (pw : ι → ℝ) (Kh : ι → ι → ℂ)
    (x z : ι → Bool) : ℝ :=
  blockG (clsOf ℓ S) (gram pw Kh) (fun a => zr (z a) * kap ℓ S x a)

theorem posterior_mean_actual_decoded (ℓ : ι → V) (S : Finset ι)
    (pw : ι → ℝ) (Kh : ι → ι → ℂ) (σ : W → ι → ℝ)
    (hσ : ∀ w a, σ w a * σ w a = 1) :
    ∀ w s, postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s =
      decodedAcceptance ℓ S pw Kh (Xread ℓ S (σ w) s) (Zdec ℓ S (σ w)) := by
  intro w s
  have hG : postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s =
      blockG (clsOf ℓ S) (gram pw Kh)
        (fun a => zr (Zdec ℓ S (σ w) a) * kap ℓ S (Xread ℓ S (σ w) s) a) := by
    have h := cond_mean_decoded (Lam ℓ S) ℓ (σ w) (hσ w) (gram pw Kh) s (repOf ℓ S)
      (fun a b hab => repOf_const ℓ S a b hab) (decSet ℓ S) (fun a => (decSet_spec ℓ S a).2)
    unfold gPiece
    rw [show (fun s => accept (gram pw Kh) (coord ℓ (σ w) s)) = pieceAccept ℓ (σ w) (gram pw Kh)
      from rfl, h]
    unfold blockG clsOf
    beta_reduce
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [kap_Xread ℓ S (σ w) (hσ w) s a, kap_Xread ℓ S (σ w) (hσ w) s b]
    unfold Zdec
    rw [zr_decide (eps_pm ℓ S (σ w) (hσ w) a), zr_decide (eps_pm ℓ S (σ w) (hσ w) b)]
    rfl
  exact hG

theorem masked_read_mass_total (ℓ : ι → V) (S : Finset ι)
    (hind : ∀ T : Finset ι, T ⊆ S → T.Nonempty → ∑ j ∈ T, ℓ j ≠ 0) :
    ∑ x : ι → Bool, maskedReadMass S x = 1 := by
  have h (x : ι → Bool) := masked_read_piece_mass ℓ S (fun (_ : Unit) _ => 1)
    (by simp) hind (fun _ => 1) () x
  calc
    _ = ∑ x : ι → Bool, ∑ s : AddChar V ℂ,
        if Xread ℓ S (fun _ => 1) s = x then 1 / (Fintype.card (AddChar V ℂ) : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simpa using (h x).symm
    _ = 1 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hn : (Fintype.card (AddChar V ℂ) : ℝ) ≠ 0 := card_addChar_pos.ne'
      field_simp

/-- Exact two-stage MSE accounting on the original sampled piece and secret.
The second-stage risk is evaluated on the unconditional coset-sign law. -/
theorem actual_decoded_reduction_mse (ℓ : ι → V) (S : Finset ι)
    (pw : ι → ℝ) (Kh : ι → ι → ℂ) (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (σ : W → ι → ℝ) (hσ : ∀ w a, σ w a * σ w a = 1)
    (hind : ∀ T : Finset ι, T ⊆ S → T.Nonempty → ∑ j ∈ T, ℓ j ≠ 0)
    (η η' : ℝ)
    (hvar : ∀ w (s : AddChar V ℂ), postVar (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s ≤ η)
    (t : (ι → Bool) → (ι → Bool) → ℝ)
    (ht : ∀ x, ∑ z, decodedSignLaw ℓ S p σ z *
      (decodedAcceptance ℓ S pw Kh x z - t x z)^2 ≤ η') :
    mse ℓ pw Kh p σ (fun w s => t (Xread ℓ S (σ w) s) (Zdec ℓ S (σ w))) ≤ η + η' := by
  let T := fun w (s : AddChar V ℂ) => t (Xread ℓ S (σ w) s) (Zdec ℓ S (σ w))
  let N : ℝ := Fintype.card (AddChar V ℂ)
  let μ := fun w => postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w))
  let g := fun w => gPiece ℓ pw Kh (σ w)
  have he (w : W) : ∑ s, (g w s - T w s)^2 =
      (∑ s, (g w s - μ w s)^2) + ∑ s, (μ w s - T w s)^2 := by
    apply orth_decomp
    intro s0 u
    dsimp [T]
    rw [Xread_post]
  have h1 (w : W) : (∑ s, (g w s - μ w s)^2) / N ≤ η :=
    bayes_mse_le _ _ η (hvar w)
  have h2 : ∑ w, p w * ((∑ s, (μ w s - T w s)^2) / N) ≤ η' := by
    dsimp [μ,T,N,g]
    simp_rw [posterior_mean_actual_decoded ℓ S pw Kh σ hσ]
    rw [regroup ℓ S p σ (fun x z => (decodedAcceptance ℓ S pw Kh x z - t x z)^2)]
    simp_rw [actual_decoded_joint_factorization ℓ S σ hσ hind p]
    calc
      _ = ∑ x, maskedReadMass S x * (∑ z, decodedSignLaw ℓ S p σ z *
          (decodedAcceptance ℓ S pw Kh x z - t x z)^2) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ ∑ x : ι → Bool, maskedReadMass S x * η' := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left (ht x)
        unfold maskedReadMass
        split_ifs <;> positivity
      _ = η' := by rw [← Finset.sum_mul, masked_read_mass_total ℓ S hind, one_mul]
  change (∑ w, p w * ((∑ s, (g w s - T w s)^2) / N)) ≤ η + η'
  simp_rw [he, add_div, mul_add]
  rw [Finset.sum_add_distrib]
  apply add_le_add _ h2
  calc
    _ ≤ ∑ w, p w * η := Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (h1 w) (hp w))
    _ = η := by rw [← Finset.sum_mul, hp1, one_mul]

end
end Nightfall.GEv6.Mix
