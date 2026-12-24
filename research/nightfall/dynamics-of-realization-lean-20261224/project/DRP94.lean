import DRRank

/-! # Theorem 9.4 and Examples 9.5, 9.6: proofs -/

open scoped Matrix

namespace Nightfall.Realization

variable {n : ℕ}

theorem Mk_zero_iff (C : Submodule (ZMod 2) (Wd n)) (k : ℕ) (X : Matrix C C ℂ) :
    Mk C k X = 0 ↔ ∀ S : Finset (Fin n), S.card ≤ k → codeMarg C S X = 0 := by
  constructor
  · intro h S hS; exact congrFun h ⟨S, hS⟩
  · intro h; funext S; exact h S.1 S.2

theorem MkU_zero_iff (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) (X : Matrix C C ℂ) :
    MkU C U k X = 0 ↔ ∀ γ, Mk C k (pinch C U γ X) = 0 := by
  constructor
  · intro h γ; exact congrFun h γ
  · intro h; funext γ; exact h γ

section Coset
variable {C U : Submodule (ZMod 2) (Wd n)} (hUC : U ≤ C)

/-- The word `t_γ + u` in the coset `γ`. -/
noncomputable def cw (p : Cosets C U × U) : C := p.1.out + ⟨p.2.1, hUC p.2.2⟩

theorem cw_mk (p : Cosets C U × U) : (Submodule.Quotient.mk (cw hUC p) : Cosets C U) = p.1 := by
  have h : (Submodule.Quotient.mk (cw hUC p) : Cosets C U) = Submodule.Quotient.mk p.1.out := by
    rw [Submodule.Quotient.eq]
    show (cw hUC p - p.1.out).1 ∈ U
    simp [cw]
  rw [h]; exact Quotient.out_eq p.1

theorem cw_bij : Function.Bijective (cw hUC) := by
  constructor
  · intro p q h
    have h1 : p.1 = q.1 := by rw [← cw_mk hUC p, ← cw_mk hUC q, h]
    refine Prod.ext h1 ?_
    have h2 := h
    unfold cw at h2
    rw [h1] at h2
    have h3 := congrArg Subtype.val (add_left_cancel h2)
    exact Subtype.ext h3
  · intro x
    have hx : (x - (Submodule.Quotient.mk x : Cosets C U).out).1 ∈ U := by
      have : (Submodule.Quotient.mk x : Cosets C U) =
          Submodule.Quotient.mk (Submodule.Quotient.mk x : Cosets C U).out :=
        (Quotient.out_eq (Submodule.Quotient.mk x : Cosets C U)).symm
      exact (Submodule.Quotient.eq (U.submoduleOf C)).1 this
    refine ⟨(Submodule.Quotient.mk x, ⟨_, hx⟩), Subtype.ext ?_⟩
    simp [cw]

open Classical in
/-- The piece of an operator on one coset, moved to the subcode. -/
noncomputable def piece (X : Matrix C C ℂ) (γ : Cosets C U) : Matrix U U ℂ :=
  Matrix.of fun u v => X (cw hUC (γ, u)) (cw hUC (γ, v))

open Classical in
theorem codeMarg_pinch (X : Matrix C C ℂ) (γ : Cosets C U) (S : Finset (Fin n))
    (p q : S → ZMod 2) :
    codeMarg C S (pinch C U γ X) p q = codeMarg U S (piece hUC X γ)
      (fun i => p i + γ.out.1 i) (fun i => q i + γ.out.1 i) := by
  have ez : ∀ a b c : ZMod 2, a + b = c ↔ b = c + a := by decide
  have ec : ∀ a b c : ZMod 2, a + b = a + c ↔ b = c := by decide
  have hp : ∀ x y : C, pinch C U γ X x y =
      if Submodule.Quotient.mk x = γ ∧ Submodule.Quotient.mk y = γ then X x y else 0 := by
    intro x y
    show Matrix.of _ x y = _
    rw [Matrix.of_apply]
  have hsum : ∀ f : C → ℂ, (∀ x, (Submodule.Quotient.mk x : Cosets C U) ≠ γ → f x = 0) →
      ∑ x, f x = ∑ u : U, f (cw hUC (γ, u)) := by
    intro f hf
    rw [← (Equiv.ofBijective _ (cw_bij hUC)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single γ]
    · rfl
    · intro δ _ hδ
      refine Finset.sum_eq_zero fun u _ => hf _ ?_
      show (Submodule.Quotient.mk (cw hUC (δ, u)) : Cosets C U) ≠ γ
      rw [cw_mk]; exact hδ
    · simp
  rw [codeMarg_apply, codeMarg_apply]
  simp only [hp]
  rw [hsum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [hsum]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [if_pos (show (Submodule.Quotient.mk (cw hUC (γ, u)) : Cosets C U) = γ ∧
        (Submodule.Quotient.mk (cw hUC (γ, v)) : Cosets C U) = γ from
          ⟨cw_mk hUC (γ, u), cw_mk hUC (γ, v)⟩)]
      have c1 : ∀ (w : U) (i : Fin n), (cw hUC (γ, w)).1 i = γ.out.1 i + w.1 i := fun _ _ => rfl
      simp only [c1, ec, piece, Matrix.of_apply]
      simp only [ez]
    · intro y hy
      rw [if_neg (show ¬ ((Submodule.Quotient.mk (cw hUC (γ, u)) : Cosets C U) = γ ∧
        (Submodule.Quotient.mk y : Cosets C U) = γ) from fun h => hy h.2), ite_self]
  · intro x hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg (show ¬ ((Submodule.Quotient.mk x : Cosets C U) = γ ∧
        (Submodule.Quotient.mk y : Cosets C U) = γ) from fun h => hx h.1), ite_self]

theorem pinch_zero_iff (X : Matrix C C ℂ) (γ : Cosets C U) (S : Finset (Fin n)) :
    codeMarg C S (pinch C U γ X) = 0 ↔ codeMarg U S (piece hUC X γ) = 0 := by
  constructor
  · intro h
    ext p q
    have := congrFun (congrFun h fun i => p i + γ.out.1 i) fun i => q i + γ.out.1 i
    rw [codeMarg_pinch hUC] at this
    have e : ∀ a b : ZMod 2, a + b + b = a := by decide
    simp only [e] at this
    exact this
  · intro h
    ext p q
    rw [codeMarg_pinch hUC, h]; rfl

open Classical in
theorem ker_MkU (k : ℕ) (X : Matrix C C ℂ) :
    MkU C U k X = 0 ↔ ∀ γ : Cosets C U, ∀ b : U, ∀ χ ∈ goodChars U k b.1,
      ∑ u : U, χ u * X (cw hUC (γ, u)) (cw hUC (γ, u + b)) = 0 := by
  rw [MkU_zero_iff]
  refine forall_congr' fun γ => ?_
  rw [Mk_zero_iff]
  have h := ker_marg U k (piece hUC X γ)
  constructor
  · intro h1
    exact h.1 fun S hS => (pinch_zero_iff hUC X γ S).1 (h1 S hS)
  · intro h1 S hS
    exact (pinch_zero_iff hUC X γ S).2 (h.2 h1 S hS)

theorem cw_add (γ : Cosets C U) (u b : U) :
    cw hUC (γ, u + b) = cw hUC (γ, u) + ⟨b.1, hUC b.2⟩ := by
  apply Subtype.ext
  funext i
  show γ.out.1 i + (u.1 i + b.1 i) = γ.out.1 i + u.1 i + b.1 i
  rw [add_assoc]

/-- An unflagged functional on a surviving sector is a combination of the flagged ones. -/
theorem old_of_flagged [Fintype C] [Fintype U] (k : ℕ) (X : Matrix C C ℂ) (b : U)
    (h : ∀ γ : Cosets C U, ∀ χ ∈ goodChars U k b.1,
      ∑ u : U, χ u * X (cw hUC (γ, u)) (cw hUC (γ, u + b)) = 0) :
    ∀ χ ∈ goodChars C k b.1, ∑ x : C, χ x * X x (x + ⟨b.1, hUC b.2⟩) = 0 := by
  classical
  letI : Fintype (Cosets C U) := Fintype.ofFinite _
  intro χ hχ
  rw [← (Equiv.ofBijective _ (cw_bij hUC)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [goodChars_eq] at hχ
  obtain ⟨a, ha, rfl⟩ := hχ
  have h1 := h γ (chi U a) (by rw [goodChars_eq]; exact ⟨a, ha, rfl⟩)
  have h2 : ∀ u : U, chi C a (cw hUC (γ, u)) = chi C a γ.out * chi U a u := by
    intro u
    unfold cw
    rw [AddChar.map_add_eq_mul]; rfl
  calc ∑ u : U, chi C a (cw hUC (γ, u)) * X (cw hUC (γ, u)) (cw hUC (γ, u) + ⟨b.1, hUC b.2⟩)
      = chi C a γ.out * ∑ u : U, chi U a u * X (cw hUC (γ, u)) (cw hUC (γ, u + b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [h2, cw_add, mul_assoc]
    _ = 0 := by rw [h1, mul_zero]

end Coset

/-! ### The three ranks -/

theorem fsum_sub {α : Type} [Finite α] (s : Set α) [Fintype s] (f : α → ℕ) :
    ∑ᶠ b ∈ s, f b = ∑ b : s, f b.1 := by
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

open Classical in
theorem rank_Mk (C : Submodule (ZMod 2) (Wd n)) (k : ℕ) :
    cRank (Mk C k) = ∑ᶠ b ∈ (C : Set (Wd n)), nChar C k b := by
  rw [fsum_sub (C : Set (Wd n))]
  refine rank_sector (J := C) (fun _ => C) (fun p => (p.2, p.2 + p.1)) ?_
    (fun b => goodChars C k b.1) (Mk C k) ?_
  · rintro ⟨b, x⟩ ⟨b', x'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : x = x' := h1
    obtain rfl : b = b' := add_left_cancel h2
    rfl
  · intro X
    rw [Mk_zero_iff]
    exact ker_marg C k X

open Classical in
theorem rank_MkU (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) (hUC : U ≤ C) :
    cRank (MkU C U k) = Nat.card (Cosets C U) * ∑ᶠ b ∈ (U : Set (Wd n)), nChar U k b := by
  letI : Fintype (Cosets C U) := Fintype.ofFinite _
  rw [fsum_sub (U : Set (Wd n))]
  have h := rank_sector (J := Cosets C U × U) (fun _ => U)
    (fun p => (cw hUC (p.1.1, p.2), cw hUC (p.1.1, p.2 + p.1.2))) ?_
    (fun j => goodChars U k j.2.1) (MkU C U k) ?_
  · rw [h, Fintype.sum_prod_type]
    show ∑ _γ : Cosets C U, ∑ b : U, nChar U k b.1 = _
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
    rfl
  · rintro ⟨⟨γ, b⟩, x⟩ ⟨⟨γ', b'⟩, x'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((cw_bij hUC).1 h1)
    have h3 := (Prod.ext_iff.1 ((cw_bij hUC).1 h2)).2
    obtain rfl : b = b' := add_left_cancel h3
    rfl
  · intro X
    rw [ker_MkU hUC]
    exact ⟨fun h j => h j.1 j.2, fun h γ b => h (γ, b)⟩

/-- The code attached to a joint sector: `U` for a flagged sector, `C` for an erased one. -/
def jv (C U : Submodule (ZMod 2) (Wd n)) :
    (Cosets C U × U) ⊕ {b : C // b.1 ∉ U} → Submodule (ZMod 2) (Wd n)
  | Sum.inl _ => U
  | Sum.inr _ => C

/-- The matrix entries of a joint sector. -/
noncomputable def jpos {C U : Submodule (ZMod 2) (Wd n)} (hUC : U ≤ C) :
    (Σ j, jv C U j) → C × C
  | ⟨Sum.inl p, x⟩ => (cw hUC (p.1, x), cw hUC (p.1, (show U from x) + p.2))
  | ⟨Sum.inr b, x⟩ => (x, (show C from x) + b.1)

/-- The characters of a joint sector. -/
def jch (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) : ∀ j, Set (AddChar (jv C U j) ℂ)
  | Sum.inl p => goodChars U k p.2.1
  | Sum.inr b => goodChars C k b.1.1

theorem cw_diff {C U : Submodule (ZMod 2) (Wd n)} (hUC : U ≤ C) (γ : Cosets C U) (u b : U)
    (x c : C) (h1 : cw hUC (γ, u) = x) (h2 : cw hUC (γ, u + b) = x + c) : c.1 ∈ U := by
  rw [cw_add, h1] at h2
  have := add_left_cancel h2
  rw [← this]; exact b.2

open Classical in
theorem rank_joint (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) (hUC : U ≤ C) :
    cRank ((Mk C k).prod (MkU C U k)) =
      Nat.card (Cosets C U) * ∑ᶠ b ∈ (U : Set (Wd n)), nChar U k b +
        ∑ᶠ b ∈ (C : Set (Wd n)) \ U, nChar C k b := by
  letI : Fintype (Cosets C U) := Fintype.ofFinite _
  have h := rank_sector (J := (Cosets C U × U) ⊕ {b : C // b.1 ∉ U}) (fun j => jv C U j)
    (jpos hUC) ?_ (jch C U k) ((Mk C k).prod (MkU C U k)) ?_
  · rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · rw [fsum_sub (U : Set (Wd n))]
      show ∑ _γ : Cosets C U, ∑ b : U, nChar U k b.1 = _
      rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
      rfl
    · rw [fsum_sub ((C : Set (Wd n)) \ U)]
      let e : {b : C // b.1 ∉ U} ≃ ↥((C : Set (Wd n)) \ U) :=
        { toFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
          invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv e _ _ fun b => rfl
  · rintro ⟨j, x⟩ ⟨j', x'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    rcases j with ⟨γ, b⟩ | b <;> rcases j' with ⟨γ', b'⟩ | b'
    · have h1' : cw hUC (γ, x) = cw hUC (γ', x') := h1
      obtain ⟨rfl, h4⟩ := Prod.ext_iff.1 ((cw_bij hUC).1 h1')
      obtain rfl : x = x' := h4
      have h2' : cw hUC (γ, (show U from x) + b) = cw hUC (γ, (show U from x) + b') := h2
      have h3 := (Prod.ext_iff.1 ((cw_bij hUC).1 h2')).2
      obtain rfl : b = b' := add_left_cancel h3
      rfl
    · exact absurd (cw_diff hUC γ x b x' b'.1 h1 h2) b'.2
    · exact absurd (cw_diff hUC γ' x' b' x b.1 h1.symm h2.symm) b.2
    · obtain rfl : x = x' := h1
      obtain rfl : b = b' := Subtype.ext (add_left_cancel (a := (show C from x)) h2)
      rfl
  · intro X
    have h0 : (Mk C k).prod (MkU C U k) X = 0 ↔ Mk C k X = 0 ∧ MkU C U k X = 0 := by
      rw [LinearMap.prod_apply]; exact Prod.mk_eq_zero
    rw [h0, Mk_zero_iff, ker_marg, ker_MkU hUC]
    constructor
    · rintro ⟨h1, h2⟩ (⟨γ, b⟩ | b) χ hχ
      · exact h2 γ b χ hχ
      · exact h1 b.1 χ hχ
    · intro h
      have h2 : ∀ γ : Cosets C U, ∀ b : U, ∀ χ ∈ goodChars U k b.1,
          ∑ u : U, χ u * X (cw hUC (γ, u)) (cw hUC (γ, u + b)) = 0 :=
        fun γ b χ hχ => h (Sum.inl (γ, b)) χ hχ
      refine ⟨fun b χ hχ => ?_, h2⟩
      by_cases hb : b.1 ∈ U
      · exact old_of_flagged hUC k X ⟨b.1, hb⟩ (fun γ => h2 γ _) χ hχ
      · exact h (Sum.inr ⟨b, hb⟩) χ hχ

/-! ### Hermitian inputs -/

open Classical in
theorem codeMarg_star (C : Submodule (ZMod 2) (Wd n)) (S : Finset (Fin n)) (X : Matrix C C ℂ) :
    codeMarg C S (star X) = star (codeMarg C S X) := by
  ext u v
  rw [Matrix.star_apply, codeMarg_apply, codeMarg_apply, star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : (∀ i : S, x.1 i = v i) ∧ (∀ i : S, y.1 i = u i) ∧ ∀ i ∉ S, x.1 i = y.1 i
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, fun i hi => (h.2.2 i hi).symm⟩, Matrix.star_apply]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2.1, h'.1, fun i hi => (h'.2.2 i hi).symm⟩, star_zero]

open Classical in
theorem pinch_star (C U : Submodule (ZMod 2) (Wd n)) (γ : Cosets C U) (X : Matrix C C ℂ) :
    pinch C U γ (star X) = star (pinch C U γ X) := by
  have hp : ∀ (X : Matrix C C ℂ) (x y : C), pinch C U γ X x y =
      if Submodule.Quotient.mk x = γ ∧ Submodule.Quotient.mk y = γ then X x y else 0 := by
    intro X x y
    show Matrix.of _ x y = _
    rw [Matrix.of_apply]
  ext x y
  rw [Matrix.star_apply, hp, hp, Matrix.star_apply]
  by_cases h : (Submodule.Quotient.mk x : Cosets C U) = γ ∧
      (Submodule.Quotient.mk y : Cosets C U) = γ
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm, star_zero]

theorem Mk_star (C : Submodule (ZMod 2) (Wd n)) (k : ℕ) (X : Matrix C C ℂ) (h : Mk C k X = 0) :
    Mk C k (star X) = 0 := by
  rw [Mk_zero_iff] at h ⊢
  intro S hS
  rw [codeMarg_star, h S hS, star_zero]

theorem MkU_star (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) (X : Matrix C C ℂ)
    (h : MkU C U k X = 0) : MkU C U k (star X) = 0 := by
  rw [MkU_zero_iff] at h ⊢
  intro γ
  rw [pinch_star]
  exact Mk_star C k _ (h γ)

theorem proof_9_4 : claim_9_4 := by
  classical
  intro n C U k hUC m gain loss
  have r1 := rank_Mk C k
  have r2 := rank_MkU C U k hUC
  have r3 := rank_joint C U k hUC
  have hsplit : ∑ᶠ b ∈ (C : Set (Wd n)), nChar C k b =
      ∑ᶠ b ∈ (U : Set (Wd n)), nChar C k b + loss := by
    have hd := finsum_mem_union (f := fun b => nChar C k b)
      (Set.disjoint_sdiff_right (s := (U : Set (Wd n))) (t := (C : Set (Wd n))))
      (Set.toFinite _) (Set.toFinite _)
    rw [Set.union_diff_cancel (show (U : Set (Wd n)) ⊆ C from hUC)] at hd
    exact hd
  have hgain : gain = (m : ℤ) * (∑ᶠ b ∈ (U : Set (Wd n)), nChar U k b : ℕ) -
      (∑ᶠ b ∈ (U : Set (Wd n)), nChar C k b : ℕ) := by
    show ∑ᶠ b ∈ (U : Set (Wd n)), ((m : ℤ) * nChar U k b - nChar C k b) = _
    rw [fsum_sub (U : Set (Wd n)), fsum_sub (U : Set (Wd n)), ← finsum_set_coe_eq_finsum_mem,
      finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    rfl
  have h0 : ∀ X, (Mk C k).prod (MkU C U k) X = 0 → (Mk C k).prod (MkU C U k) (star X) = 0 := by
    intro X hX
    rw [LinearMap.prod_apply] at hX ⊢
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hX
    exact Prod.mk_eq_zero.2 ⟨Mk_star C k X h1, MkU_star C U k X h2⟩
  refine ⟨r1, r2, r3, ?_, ?_, ?_, hRank_eq _ (Mk_star C k), hRank_eq _ (MkU_star C U k),
    hRank_eq _ h0⟩
  · rw [r3, r2]
  · rw [r3, r1, hsplit, hgain]
    show ((m * _ + loss : ℕ) : ℤ) = _
    generalize ∑ᶠ b ∈ (U : Set (Wd n)), nChar U k b = x
    generalize ∑ᶠ b ∈ (U : Set (Wd n)), nChar C k b = y
    push_cast; ring
  · rw [r2, r1, hsplit, hgain]
    show _ = ((m * _ : ℕ) : ℤ) - _
    generalize ∑ᶠ b ∈ (U : Set (Wd n)), nChar U k b = x
    generalize ∑ᶠ b ∈ (U : Set (Wd n)), nChar C k b = y
    push_cast; ring

/-! ### Examples 9.5 and 9.6 -/

theorem nChar_zero (V : Submodule (ZMod 2) (Wd n)) :
    nChar V 0 0 = 1 ∧ ∀ b, b ≠ 0 → nChar V 0 b = 0 := by
  constructor
  · have : goodChars V 0 0 = {chi V 0} := by
      rw [goodChars_eq]
      have h : {a : Wd n | jointWt a 0 ≤ 0} = {0} := by
        ext a
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, jointWt, Nat.le_zero,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_or,
          not_not]
        constructor
        · intro h; funext i; exact (h (x := i)).1
        · rintro rfl i; exact ⟨rfl, rfl⟩
      rw [h, Set.image_singleton]
    rw [nChar, this, Set.ncard_singleton]
  · intro b hb
    have : goodChars V 0 b = ∅ := by
      rw [goodChars_eq, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro a ha
      simp only [Set.mem_setOf_eq, jointWt, Nat.le_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_or, not_not] at ha
      exact hb (funext fun i => (ha (x := i)).2)
    rw [nChar, this, Set.ncard_empty]

theorem fsum_zero (V W : Submodule (ZMod 2) (Wd n)) :
    ∑ᶠ b ∈ (V : Set (Wd n)), nChar W 0 b = 1 := by
  classical
  rw [finsum_eq_single _ 0 fun b hb => by rw [(nChar_zero W).2 b hb]; exact finsum_zero,
    finsum_eq_if, if_pos (show (0 : Wd n) ∈ (V : Set (Wd n)) from V.zero_mem), (nChar_zero W).1]

theorem proof_9_6 : claim_9_6 := by
  intro n C U hUC
  obtain ⟨r1, r2, r3, -⟩ := proof_9_4 n C U 0 hUC
  rw [fsum_zero] at r1 r2 r3
  refine ⟨fun V => nChar_zero V, r1, by rw [r2, mul_one], ?_⟩
  rw [r3, finsum_mem_of_eqOn_zero, mul_one, add_zero]
  intro b hb
  refine (nChar_zero C).2 b ?_
  rintro rfl
  exact hb.2 U.zero_mem

theorem chi_top_inj : Function.Injective (chi (⊤ : Submodule (ZMod 2) (Wd 2))) := by
  intro a a' h
  have key : ∀ c d : ZMod 2, sg c = sg d → c = d := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have s1 : sg 1 = -1 := by simp [sg, ZMod.val_one]
    intro c d
    rcases h2 c with rfl | rfl <;> rcases h2 d with rfl | rfl <;>
      simp only [sg_zero, s1, implies_true] <;> intro hh <;> exfalso <;> norm_num at hh
  funext i
  have h1 := DFunLike.congr_fun h (⟨Pi.single i 1, trivial⟩ : (⊤ : Submodule (ZMod 2) (Wd 2)))
  rw [chi_apply, chi_apply] at h1
  have h3 := key _ _ h1
  simpa [Pi.single_apply] using h3

theorem nChar_top (b : Wd 2) : nChar (⊤ : Submodule (ZMod 2) (Wd 2)) 1 b =
    (Finset.univ.filter fun a : Wd 2 => jointWt a b ≤ 1).card := by
  rw [nChar, goodChars_eq, Set.ncard_image_of_injective _ chi_top_inj, ← Set.ncard_coe_finset]
  congr 1; ext a; simp

theorem nChar_exU (b : Wd 2) (hb : b = ![0, 0] ∨ b = ![1, 0]) : nChar exU 1 b = 2 := by
  have e0 : ∀ a : Wd 2, chi exU a = chi exU ![a 0, 0] := by
    intro a
    ext x
    rw [chi_apply, chi_apply]
    have hx : x.1 1 = 0 := x.2
    simp [Fin.sum_univ_two, hx]
  have hne : chi exU ![0, 0] ≠ chi exU ![1, 0] := by
    intro h
    have h1 := DFunLike.congr_fun h (⟨![1, 0], rfl⟩ : exU)
    rw [chi_apply, chi_apply] at h1
    simp [Fin.sum_univ_two, sg, ZMod.val_one] at h1
    norm_num at h1
  have : goodChars exU 1 b = {chi exU ![0, 0], chi exU ![1, 0]} := by
    rw [goodChars_eq]
    apply Set.Subset.antisymm
    · rintro _ ⟨a, -, rfl⟩
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h2 (a 0) with h | h
      · left; rw [e0 a, h]
      · right; rw [Set.mem_singleton_iff, e0 a, h]
    · have w1 : jointWt ![0, 0] b ≤ 1 := by rcases hb with rfl | rfl <;> decide
      have w2 : jointWt ![1, 0] b ≤ 1 := by rcases hb with rfl | rfl <;> decide
      rintro _ (rfl | rfl)
      · exact ⟨_, w1, rfl⟩
      · exact ⟨_, w2, rfl⟩
  rw [nChar, this, Set.ncard_pair hne]

theorem card_cosets_ex : Nat.card (Cosets ⊤ exU) = 2 := by
  let f : (⊤ : Submodule (ZMod 2) (Wd 2)) →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj 1).comp (Submodule.subtype _)
  have hf : Function.Surjective f := fun c => ⟨⟨![0, c], trivial⟩, rfl⟩
  have hk : LinearMap.ker f = exU.submoduleOf ⊤ := by ext x; exact Iff.rfl
  have e := Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv
  rw [hk, Nat.card_zmod] at e
  exact e

theorem proof_9_5 : claim_9_5 := by
  have t00 : nChar (⊤ : Submodule (ZMod 2) (Wd 2)) 1 ![0, 0] = 3 := by rw [nChar_top]; decide
  have t10 : nChar (⊤ : Submodule (ZMod 2) (Wd 2)) 1 ![1, 0] = 2 := by rw [nChar_top]; decide
  have t01 : nChar (⊤ : Submodule (ZMod 2) (Wd 2)) 1 ![0, 1] = 2 := by rw [nChar_top]; decide
  have t11 : nChar (⊤ : Submodule (ZMod 2) (Wd 2)) 1 ![1, 1] = 0 := by rw [nChar_top]; decide
  have u00 := nChar_exU ![0, 0] (Or.inl rfl)
  have u10 := nChar_exU ![1, 0] (Or.inr rfl)
  have s1 : ((⊤ : Submodule (ZMod 2) (Wd 2)) : Set (Wd 2)) =
      ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Wd 2)) := by
    ext x
    have : ∀ x : Wd 2, x ∈ ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Wd 2)) := by decide
    exact ⟨fun _ => Finset.mem_coe.2 (this x), fun _ => trivial⟩
  have s2 : (exU : Set (Wd 2)) = ({![0, 0], ![1, 0]} : Finset (Wd 2)) := by
    ext x
    have : ∀ x : Wd 2, x 1 = 0 ↔ x ∈ ({![0, 0], ![1, 0]} : Finset (Wd 2)) := by decide
    exact (this x).trans Finset.mem_coe.symm
  have s3 : ((⊤ : Submodule (ZMod 2) (Wd 2)) : Set (Wd 2)) \ exU =
      ({![0, 1], ![1, 1]} : Finset (Wd 2)) := by
    ext x
    have : ∀ x : Wd 2, ¬ x 1 = 0 ↔ x ∈ ({![0, 1], ![1, 1]} : Finset (Wd 2)) := by decide
    exact ⟨fun h => Finset.mem_coe.2 ((this x).1 h.2),
      fun h => ⟨trivial, (this x).2 (Finset.mem_coe.1 h)⟩⟩
  obtain ⟨r1, r2, r3, -⟩ := proof_9_4 2 ⊤ exU 1 le_top
  rw [s1, finsum_mem_coe_finset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, t00, t10, t01, t11] at r1
  rw [s3] at r3
  rw [card_cosets_ex, s2, finsum_mem_coe_finset, Finset.sum_insert (by decide),
    Finset.sum_singleton, u00, u10] at r2 r3
  rw [finsum_mem_coe_finset, Finset.sum_insert (by decide), Finset.sum_singleton, t01,
    t11] at r3
  refine ⟨?_, card_cosets_ex, t00, t10, t01, t11, u00, u10, r1, r2, r3⟩
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨x 0, ?_⟩
    have hx1 : x 1 = 0 := hx
    funext i; fin_cases i <;> simp [hx1]
  · rintro ⟨c, rfl⟩
    show (c • ![1, 0] : Wd 2) 1 = 0
    simp

end Nightfall.Realization
