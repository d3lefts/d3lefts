import GESlowLeakActualInjectionLaw

namespace Nightfall.GEv6.InjectionLaw
open Finset
noncomputable section
variable {T A : Type} [Fintype T] [Fintype A] [DecidableEq A]

/-- Finite partial relabeling extends by any equivalence of the two
unused alphabets. This is the exact reason unobserved occupied keys do
not change the probability of the labels in a prescribed pattern. -/
theorem permutation_sends_embedding (a b : T ↪ A) :
    ∃ π : Equiv.Perm A, ∀ i,π (a i)=b i := by
  classical
  let s : Set A := Set.range a
  let t : Set A := Set.range b
  let ea : T ≃ s := Equiv.ofInjective _ a.injective
  let eb : T ≃ t := Equiv.ofInjective _ b.injective
  let est : s ≃ t := ea.symm.trans eb
  have hcard : Fintype.card (↥sᶜ) = Fintype.card (↥tᶜ) := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,Fintype.card_congr est]
  let w := (Equiv.Set.compl est).symm (Fintype.equivOfCardEq hcard)
  refine ⟨w.val,fun i => ?_⟩
  have h := w.property (ea i)
  change w.val (a i) = (eb (ea.symm (ea i))).val at h
  rw [ea.symm_apply_apply] at h
  exact h

def permuteEmbedding (a : T ↪ A) (π : Equiv.Perm A) : T ↪ A :=
  a.trans π.toEmbedding

private def postcomposePermutation (τ : Equiv.Perm A) : Equiv.Perm (Equiv.Perm A) where
  toFun π := π.trans τ
  invFun π := π.trans τ.symm
  left_inv π := by ext x; simp
  right_inv π := by ext x; simp

theorem permuted_embedding_mass_eq (a b c : T ↪ A) :
    uniformPush (permuteEmbedding a) b=uniformPush (permuteEmbedding a) c := by
  classical
  obtain ⟨τ,hτ⟩ := permutation_sends_embedding b c
  have he (π : Equiv.Perm A) :
      permuteEmbedding a π=b ↔ permuteEmbedding a ((postcomposePermutation τ) π)=c := by
    constructor
    · intro h
      apply DFunLike.ext
      intro i
      have hi := congrArg (fun (e : T ↪ A) => e i) h
      change τ (π (a i)) = c i
      change π (a i)=b i at hi
      rw [hi,hτ]
    · intro h
      apply DFunLike.ext
      intro i
      apply τ.injective
      have hi := congrArg (fun (e : T ↪ A) => e i) h
      change τ (π (a i))=c i at hi
      change τ (π (a i)) = τ (b i)
      rw [hi,hτ]
  unfold uniformPush
  congr 1
  refine Fintype.sum_equiv (postcomposePermutation τ) _ _ (fun π => ?_)
  exact if_congr (he π) (fun _ => rfl) (fun _ => rfl)

/-- The image of any fixed ordered distinct inputs under a uniform
permutation is uniform over all ordered distinct labels. -/
theorem uniform_relabel_embedding_mass (a b : T ↪ A) :
    uniformPush (permuteEmbedding a) b= ((Fintype.card A).descFactorial (Fintype.card T):ℝ)⁻¹ := by
  classical
  letI : Nonempty (T ↪ A) := ⟨a⟩
  letI : Nonempty (Equiv.Perm A) := ⟨Equiv.refl A⟩
  have h := uniform_push_total (permuteEmbedding a)
  have hs : ∑ c,uniformPush (permuteEmbedding a) c =
      (Fintype.card (T ↪ A):ℝ)*uniformPush (permuteEmbedding a) b := by
    calc
      _ = ∑ _c : T ↪ A,uniformPush (permuteEmbedding a) b :=
        sum_congr rfl fun c _ => permuted_embedding_mass_eq a c b
      _ = _ := by simp [nsmul_eq_mul]
  have hc : (Fintype.card (T ↪ A):ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α:=T ↪ A)
  have hh : uniformPush (permuteEmbedding a) b = (Fintype.card (T ↪ A):ℝ)⁻¹ := by
    rw [hs] at h
    rw [← one_div]
    exact (eq_div_iff hc).2 (by simpa only [mul_comm] using h)
  simpa only [Fintype.card_embedding_eq] using hh

end
end Nightfall.GEv6.InjectionLaw
