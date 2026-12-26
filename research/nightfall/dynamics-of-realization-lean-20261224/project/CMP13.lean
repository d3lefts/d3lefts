import CMS13

/-! # Monograph Sections 12.2 and 13: proofs -/

namespace Nightfall.Monograph

theorem proof_12_2 : claim_12_2 := by
  constructor
  · intro A B _ _ p h0 h1 q
    have hq0 : ∀ a, 0 ≤ q a := fun a => Finset.sum_nonneg fun b _ => h0 _
    have hle : ∀ a b, p (a, b) ≤ q a := fun a b =>
      Finset.single_le_sum (f := fun b => p (a, b)) (fun b _ => h0 _) (Finset.mem_univ b)
    have key : ∀ a, q a * shannon (fun b => p (a, b) / q a) =
        ∑ b, Real.negMulLog (p (a, b)) - Real.negMulLog (q a) := by
      intro a
      unfold shannon
      rcases (hq0 a).eq_or_lt with hz | hpos
      · have hp : ∀ b, p (a, b) = 0 := fun b => le_antisymm (by rw [hz]; exact hle a b) (h0 _)
        simp [← hz, hp]
      · have e : ∀ b, q a * Real.negMulLog (p (a, b) / q a) =
            Real.negMulLog (p (a, b)) + p (a, b) * Real.log (q a) := by
          intro b
          rcases (h0 (a, b)).eq_or_lt with hz | hp
          · simp [← hz]
          · unfold Real.negMulLog
            rw [Real.log_div hp.ne' hpos.ne']
            field_simp
            ring
        rw [Finset.mul_sum]
        simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul]
        show _ + q a * Real.log (q a) = _
        unfold Real.negMulLog; ring
    have hent : ∀ a, 0 ≤ q a * shannon (fun b => p (a, b) / q a) := by
      intro a
      refine mul_nonneg (hq0 a) (Finset.sum_nonneg fun b _ => Real.negMulLog_nonneg
        (div_nonneg (h0 _) (hq0 a)) (div_le_one_of_le₀ (hle a b) (hq0 a)))
    have hsum : shannon p - shannon q = ∑ a, q a * shannon (fun b => p (a, b) / q a) := by
      simp only [key, Finset.sum_sub_distrib]
      unfold shannon
      rw [Fintype.sum_prod_type]
    exact ⟨hsum, hsum ▸ Finset.sum_nonneg fun a _ => hent a⟩
  · intro A _ _ a₀
    unfold shannon
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h : a = a₀ <;> simp [h]

theorem proof_13_1 : claim_13_1 := by
  intro R E B E' B' E'' B'' Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D D' D'' s s' s'' TE TB UE UB hs hs' hs''
    hs0 hT hU
  have hdef : ∀ b, defect s s' TE TB b ∈ LinearMap.ker D' := by
    intro b
    rw [LinearMap.mem_ker, defect, map_sub, hT, hs, hs', sub_self]
  have hker : ∀ r ∈ LinearMap.ker D, TE r ∈ LinearMap.ker D' := by
    intro r hr
    rw [LinearMap.mem_ker] at hr ⊢
    rw [hT, hr, map_zero]
  refine ⟨fun e b => ⟨fun h => ⟨e - s b, ?_, by abel⟩, ?_⟩, hdef, fun b r hr => ⟨hker r hr, ?_⟩,
    fun b => ?_, fun L b => ?_, fun L => ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, h, hs, sub_self]
  · rintro ⟨r, hr, rfl⟩
    rw [map_add, hs, LinearMap.mem_ker.1 hr, add_zero]
  · rw [map_add, defect]; abel
  · simp only [defect, Function.comp_apply, map_sub]; abel
  · ext y
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨L (e - s b), ⟨e - s b, ?_, rfl⟩, by rw [map_sub]; abel⟩
      show e - s b ∈ LinearMap.ker D
      rw [LinearMap.mem_ker, map_sub, show D e = b from he, hs, sub_self]
    · rintro ⟨z, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨s b + r, ?_, map_add _ _ _⟩
      show D (s b + r) = b
      rw [map_add, hs, LinearMap.mem_ker.1 hr, add_zero]
  · let f : LinearMap.ker D →ₗ[R] (LinearMap.ker D).map L :=
      (L.comp (LinearMap.ker D).subtype).codRestrict _ fun x => ⟨x, x.2, rfl⟩
    have hf : Function.Surjective f := by
      rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hk : (LinearMap.ker L).submoduleOf (LinearMap.ker D) = LinearMap.ker f := by
      ext x
      rw [LinearMap.mem_ker, ← Subtype.coe_inj]
      exact Iff.rfl
    exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf)⟩
  · let Q := ((LinearMap.ker D).map TE).submoduleOf (LinearMap.ker D')
    have hmem : ∀ b : LinearMap.ker TB, ∀ e, D e = b → TE e ∈ LinearMap.ker D' := by
      intro b e he
      rw [LinearMap.mem_ker, hT, he]; exact b.2
    have hind : ∀ (e₁ e₂ : E) (h₁ : TE e₁ ∈ LinearMap.ker D') (h₂ : TE e₂ ∈ LinearMap.ker D'),
        D e₁ = D e₂ → (Submodule.Quotient.mk ⟨TE e₁, h₁⟩ : ↥(LinearMap.ker D') ⧸ Q) =
          Submodule.Quotient.mk ⟨TE e₂, h₂⟩ := by
      intro e₁ e₂ h₁ h₂ h
      rw [Submodule.Quotient.eq]
      refine ⟨e₁ - e₂, ?_, map_sub _ _ _⟩
      show e₁ - e₂ ∈ LinearMap.ker D
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    let del : LinearMap.ker TB →ₗ[R] ↥(LinearMap.ker D') ⧸ Q :=
      { toFun := fun b => Submodule.Quotient.mk ⟨TE (s b), hmem b _ (hs b)⟩
        map_add' := by
          intro x y
          rw [← Submodule.Quotient.mk_add]
          have h := hind (s ((x + y : LinearMap.ker TB) : B)) (s x + s y) (hmem (x + y) _ (hs _))
            (hmem (x + y) _ (by rw [map_add, hs, hs]; rfl)) (by rw [map_add, hs, hs, hs]; rfl)
          rw [h]; congr 1; ext; exact map_add _ _ _
        map_smul' := by
          intro c x
          rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
          have h := hind (s ((c • x : LinearMap.ker TB) : B)) (c • s x) (hmem (c • x) _ (hs _))
            (hmem (c • x) _ (by rw [map_smul, hs]; rfl)) (by rw [map_smul, hs, hs]; rfl)
          rw [h]; congr 1; ext; exact map_smul _ _ _ }
    have hdel : ∀ (b : LinearMap.ker TB) (e : E) (he : D e = b),
        del b = Submodule.Quotient.mk ⟨TE e, hmem b e he⟩ := fun b e he =>
      hind _ _ _ _ (by rw [hs, he])
    refine ⟨del, fun b h => ?_, fun e he => ?_, fun b => ?_, fun k => ?_, fun e' => ?_,
      fun b' => ⟨s' b', hs' b'⟩⟩
    · show Submodule.Quotient.mk _ = _
      congr 1; ext
      show TE (s b) = TE (s b) - s' (TB b)
      rw [LinearMap.mem_ker.1 b.2, hs0, sub_zero]
    · rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
      exact ⟨fun h => ⟨h, he⟩, fun h => h.1⟩
    · constructor
      · intro h
        have h1 := (Submodule.Quotient.mk_eq_zero _).1 h
        obtain ⟨r, hr, hr'⟩ : ∃ r ∈ LinearMap.ker D, TE r = TE (s b) := h1
        refine ⟨s b - r, by rw [map_sub, hr', sub_self], ?_⟩
        rw [map_sub, hs, LinearMap.mem_ker.1 hr, sub_zero]
      · rintro ⟨e, he, hb⟩
        rw [hdel b e hb, Submodule.Quotient.mk_eq_zero]
        exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact he.symm⟩
    · constructor
      · rintro ⟨b, hb⟩
        have h1 : (Submodule.Quotient.mk ⟨TE (s b), hmem b _ (hs b)⟩ : ↥(LinearMap.ker D') ⧸ Q) =
          Submodule.Quotient.mk k := hb
        rw [Submodule.Quotient.eq] at h1
        obtain ⟨r, _, hr⟩ : ∃ r ∈ LinearMap.ker D, TE r = TE (s b) - k := h1
        exact ⟨s b - r, by rw [map_sub, hr]; abel⟩
      · rintro ⟨e, he⟩
        have hb : D e ∈ LinearMap.ker TB := by
          rw [LinearMap.mem_ker, ← hT, he]; exact k.2
        refine ⟨⟨D e, hb⟩, ?_⟩
        rw [hdel ⟨D e, hb⟩ e rfl]
        congr 1; ext; exact he
    · constructor
      · rintro ⟨b, hb⟩
        refine ⟨e' - TE (s b), ?_, s b, by abel⟩
        rw [LinearMap.mem_ker, map_sub, hT, hs, hb, sub_self]
      · rintro ⟨k, hk, e, he⟩
        refine ⟨D e, ?_⟩
        rw [← hT, he, map_sub, LinearMap.mem_ker.1 hk, sub_zero]

section Lattice
variable {E : Type} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

theorem sup_zero_add (a b : E) : (a - b) ⊔ 0 + b = a ⊔ b := by
  rw [sup_add, sub_add_cancel, zero_add]

theorem sub_inf_self (a b : E) : (a - b) ⊔ 0 = a - a ⊓ b := by
  have h1 := sup_zero_add a b
  have h2 := inf_add_sup a b
  rw [eq_sub_iff_add_eq]
  have h3 : (a - b) ⊔ 0 = a ⊔ b - b := by rw [← h1]; abel
  rw [h3]
  have h4 : a ⊔ b = a + b - a ⊓ b := by rw [← h2]; abel
  rw [h4]; abel

theorem pos_sub_neg (j : E) : j ⊔ 0 - (-j) ⊔ 0 = j := by
  have h := sup_zero_add j 0
  have h2 := sup_zero_add 0 j
  rw [zero_sub] at h2
  rw [sup_comm j 0, ← h2]; abel

theorem pos_inf_neg (j : E) : (j ⊔ 0) ⊓ ((-j) ⊔ 0) = 0 := by
  have h1 := sub_inf_self (j ⊔ 0) ((-j) ⊔ 0)
  rw [pos_sub_neg] at h1
  have h2 : (j ⊔ 0) ⊓ ((-j) ⊔ 0) = j ⊔ 0 - (j ⊔ 0 - (j ⊔ 0) ⊓ ((-j) ⊔ 0)) := by abel
  rw [h2, ← h1, sub_self]

variable (τ : Reversal E)

theorem Reversal.mono {a b : E} (h : a ≤ b) : τ.toFun a ≤ τ.toFun b := by
  rw [← sup_eq_right] at h ⊢
  rw [← τ.sup, h]

theorem Reversal.pos {a : E} (h : 0 ≤ a) : 0 ≤ τ.toFun a := by
  have := τ.mono h; rwa [map_zero] at this

theorem Reversal.posPart {j : E} (h : τ.toFun j = -j) : τ.toFun (j ⊔ 0) = (-j) ⊔ 0 := by
  rw [τ.sup, h, map_zero]

end Lattice

theorem proof_13_2 : claim_13_2 := by
  intro E F G _ _ _ _ _ _ _ _ _ τ τ' j hj
  have hp : τ.toFun (j ⊔ 0) = (-j) ⊔ 0 := τ.posPart hj
  have hres : ∀ f, 0 ≤ f → f - τ.toFun f = j →
      0 ≤ f - j ⊔ 0 ∧ τ.toFun (f - j ⊔ 0) = f - j ⊔ 0 := by
    intro f h0 hf
    have h1 : j ≤ f := by
      have := τ.pos h0
      rw [← hf]; exact sub_le_self f this
    refine ⟨sub_nonneg.2 (sup_le h1 h0), ?_⟩
    have h2 : τ.toFun f = f - j := by rw [← hf]; abel
    rw [map_sub, hp, h2]
    nth_rewrite 1 [← pos_sub_neg j]; abel
  refine ⟨fun f => ⟨?_, ?_⟩, fun f h0 hf => ⟨fun h => ?_, ?_⟩, fun T hT hTτ => ?_⟩
  · rintro ⟨hf, h0⟩
    obtain ⟨h1, h2⟩ := hres f h0 hf
    exact ⟨f - j ⊔ 0, by rw [h2, sub_self], h1, by abel⟩
  · rintro ⟨r, hr, h0, rfl⟩
    refine ⟨?_, add_nonneg le_sup_right h0⟩
    rw [map_add, hp]
    have : j ⊔ 0 + r - ((-j) ⊔ 0 + τ.toFun r) = (j ⊔ 0 - (-j) ⊔ 0) + (r - τ.toFun r) := by abel
    rw [this, hr, pos_sub_neg, add_zero]
  · obtain ⟨h1, h2⟩ := hres f h0 hf
    have h3 : f - j ⊔ 0 ∈ Set.Icc 0 f := ⟨h1, sub_le_self _ le_sup_right⟩
    have h4 := h h3 ⟨le_rfl, h0⟩ (show f - j ⊔ 0 - τ.toFun (f - j ⊔ 0) = 0 - τ.toFun 0 by
      rw [h2, sub_self, map_zero, sub_zero])
    exact sub_eq_zero.1 h4
  · rintro rfl g hg h hh hgh
    have hgh' : g - τ.toFun g = h - τ.toFun h := hgh
    have hle : ∀ a ∈ Set.Icc 0 (j ⊔ 0), ∀ b ∈ Set.Icc 0 (j ⊔ 0),
        a - τ.toFun a = b - τ.toFun b → a ≤ b := by
      intro a ha b hb hab
      have e : τ.toFun (a - b) = a - b := by
        rw [map_sub]
        have : τ.toFun a - τ.toFun b = a - b - ((a - τ.toFun a) - (b - τ.toFun b)) := by abel
        rw [this, hab, sub_self, sub_zero]
      have h1 : a - b ≤ j ⊔ 0 := (sub_le_self _ hb.1).trans ha.2
      have h2 : a - b ≤ (-j) ⊔ 0 := by
        have := τ.mono h1
        rwa [e, hp] at this
      have h3 := le_inf h1 h2
      rw [pos_inf_neg] at h3
      exact sub_nonpos.1 h3
    exact le_antisymm (hle g hg h hh hgh') (hle h hh g hg hgh'.symm)
  · have e1 : T j = T (j ⊔ 0) - T ((-j) ⊔ 0) := by rw [← map_sub, pos_sub_neg]
    have e2 : T (j ⊔ 0) - T j ⊔ 0 = T (j ⊔ 0) ⊓ T ((-j) ⊔ 0) := by
      rw [e1, sub_inf_self, sub_sub_cancel]
    refine ⟨e2, ?_, ?_, fun U => ?_⟩
    · rw [e2]; exact le_inf (hT _ le_sup_right) (hT _ le_sup_right)
    · have h1 : τ'.toFun (T j) = -T j := by rw [← hTτ, hj, map_neg]
      have h2 : τ'.toFun (T (j ⊔ 0)) = T ((-j) ⊔ 0) := by rw [← hTτ, hp]
      have aux : ∀ a b c : F, a - b = c → b = a - c := by
        intro a b c h; rw [← h]; abel
      rw [map_sub, h2, τ'.posPart h1, aux _ _ _ e1.symm, aux _ _ _ (pos_sub_neg (T j))]; abel
    · rw [map_sub]; abel

end Nightfall.Monograph
