import DRS9

/-! # Ranks of sector observation maps (used in Section 9.3) -/

open scoped Matrix ComplexConjugate

namespace Nightfall.Realization

/-! ### The generic sector lemma -/

theorem char_orth {A : Type} [AddCommGroup A] [Fintype A] (χ ψ : AddChar A ℂ) :
    ∑ v, χ v * ψ (-v) = if χ = ψ then (Fintype.card A : ℂ) else 0 := by
  classical
  have h := AddChar.sum_eq_ite (χ - ψ)
  simp only [AddChar.sub_apply, sub_eq_zero] at h
  convert h using 2

theorem rank_sector {D F J : Type} [Fintype D] [Fintype J] [AddCommGroup F] [Module ℂ F]
    (A : J → Type) [∀ j, AddCommGroup (A j)] [∀ j, Fintype (A j)] (pos : (Σ j, A j) → D × D)
    (hpos : Function.Injective pos) (G : ∀ j, Set (AddChar (A j) ℂ)) (M : Matrix D D ℂ →ₗ[ℂ] F)
    (hker : ∀ X, M X = 0 ↔ ∀ j, ∀ χ ∈ G j, ∑ v, χ v * X (pos ⟨j, v⟩).1 (pos ⟨j, v⟩).2 = 0) :
    cRank M = ∑ j, (G j).ncard := by
  classical
  have hfin : ∀ j, Finite (AddChar (A j) ℂ) := fun j => inferInstance
  letI : ∀ j, Fintype (G j) := fun j => Fintype.ofFinite _
  let I := Σ j, G j
  let N : Matrix D D ℂ →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun X i => ∑ v, i.2.1 v * X (pos ⟨i.1, v⟩).1 (pos ⟨i.1, v⟩).2
      map_add' := by
        intro X Y; funext i
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := by
        intro c X; funext i
        simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring }
  have hNX : ∀ X i, N X i = ∑ v, i.2.1 v * X (pos ⟨i.1, v⟩).1 (pos ⟨i.1, v⟩).2 := fun _ _ => rfl
  have hk : LinearMap.ker M = LinearMap.ker N := by
    ext X
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hker]
    constructor
    · intro h; funext i; exact h i.1 i.2.1 i.2.2
    · intro h j χ hχ; exact congrFun h ⟨j, χ, hχ⟩
  have hs : LinearMap.range N = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro g
    let Y : (Σ j, A j) → ℂ := fun p => (Fintype.card (A p.1) : ℂ)⁻¹ *
      ∑ ψ : G p.1, g ⟨p.1, ψ⟩ * ψ.1 (-p.2)
    let Z : Matrix D D ℂ := Matrix.of fun x y => Function.extend pos Y 0 (x, y)
    refine ⟨Z, ?_⟩
    funext i
    obtain ⟨j, χ⟩ := i
    rw [hNX]
    have h1 : ∀ v, Z (pos ⟨j, v⟩).1 (pos ⟨j, v⟩).2 = Y ⟨j, v⟩ := by
      intro v
      show Function.extend pos Y 0 (pos ⟨j, v⟩) = _
      exact hpos.extend_apply Y 0 ⟨j, v⟩
    have hc : (Fintype.card (A j) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    calc ∑ v, χ.1 v * Z (pos ⟨j, v⟩).1 (pos ⟨j, v⟩).2
        = ∑ v, ∑ ψ : G j, (Fintype.card (A j) : ℂ)⁻¹ * (g ⟨j, ψ⟩ * (χ.1 v * ψ.1 (-v))) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [h1]
          simp only [Y, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ψ _ => by ring
      _ = ∑ ψ : G j, (Fintype.card (A j) : ℂ)⁻¹ * (g ⟨j, ψ⟩ *
            if χ.1 = ψ.1 then (Fintype.card (A j) : ℂ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, char_orth]
      _ = g ⟨j, χ⟩ := by
          rw [Finset.sum_eq_single χ]
          · rw [if_pos rfl]; field_simp
          · intro ψ _ hψ
            rw [if_neg fun h => hψ (Subtype.ext h.symm)]; simp
          · simp
  have e1 := M.finrank_range_add_finrank_ker
  have e2 := N.finrank_range_add_finrank_ker
  rw [hk] at e1
  rw [hs, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at e2
  have e3 : ∑ j, Fintype.card (G j) = ∑ j, (G j).ncard :=
    Finset.sum_congr rfl fun j _ => by
      rw [← Nat.card_eq_fintype_card]; rfl
  unfold cRank
  omega

/-! ### Real rank on Hermitian operators -/

theorem finrank_herm {D : Type} [Fintype D] (P : Submodule ℂ (Matrix D D ℂ))
    (hP : ∀ X ∈ P, star X ∈ P) :
    Module.finrank ℝ ↥(P.restrictScalars ℝ ⊓ selfAdjoint.submodule ℝ (Matrix D D ℂ)) =
      Module.finrank ℂ P := by
  classical
  set H := P.restrictScalars ℝ ⊓ selfAdjoint.submodule ℝ (Matrix D D ℂ) with hH
  have hHs : ∀ X, X ∈ H ↔ X ∈ P ∧ star X = X := fun X => Iff.rfl
  let f : (H × H) →ₗ[ℝ] P.restrictScalars ℝ :=
    { toFun := fun p => ⟨p.1.1 + Complex.I • p.2.1,
        P.add_mem ((hHs _).1 p.1.2).1 (P.smul_mem _ ((hHs _).1 p.2.2).1)⟩
      map_add' := by
        intro p q; apply Subtype.ext
        show (p.1.1 + q.1.1) + Complex.I • (p.2.1 + q.2.1) =
          (p.1.1 + Complex.I • p.2.1) + (q.1.1 + Complex.I • q.2.1)
        rw [smul_add]; abel
      map_smul' := by
        intro c p; apply Subtype.ext
        show c • p.1.1 + Complex.I • (c • p.2.1) = c • (p.1.1 + Complex.I • p.2.1)
        rw [smul_add, smul_comm] }
  have hf : ∀ p, (f p).1 = p.1.1 + Complex.I • p.2.1 := fun _ => rfl
  have hstar : ∀ p : H × H, star (f p).1 = p.1.1 - Complex.I • p.2.1 := by
    intro p
    rw [hf, star_add, star_smul, ((hHs _).1 p.1.2).2, ((hHs _).1 p.2.2).2]
    simp [sub_eq_add_neg]
  have hinj : Function.Injective f := by
    intro p q h
    have h1 : (f p).1 = (f q).1 := congrArg Subtype.val h
    have h2 : star (f p).1 = star (f q).1 := congrArg star h1
    rw [hstar, hstar] at h2
    rw [hf, hf] at h1
    have a1 : p.1.1 = q.1.1 := by
      have : (2 : ℂ) • p.1.1 = (2 : ℂ) • q.1.1 := by
        rw [two_smul, two_smul]
        calc p.1.1 + p.1.1 = (p.1.1 + Complex.I • p.2.1) + (p.1.1 - Complex.I • p.2.1) := by abel
          _ = (q.1.1 + Complex.I • q.2.1) + (q.1.1 - Complex.I • q.2.1) := by rw [h1, h2]
          _ = q.1.1 + q.1.1 := by abel
      exact smul_right_injective _ (two_ne_zero) this
    have a2 : p.2.1 = q.2.1 := by
      rw [a1] at h1
      exact smul_right_injective _ Complex.I_ne_zero (add_left_cancel h1)
    exact Prod.ext (Subtype.ext a1) (Subtype.ext a2)
  have hsurj : Function.Surjective f := by
    rintro ⟨X, hX⟩
    have hX' : X ∈ P := hX
    have m1 : (1 / 2 : ℂ) • (X + star X) ∈ H := (hHs _).2
      ⟨P.smul_mem _ (P.add_mem hX' (hP X hX')), by
        rw [star_smul, star_add, star_star, add_comm]; simp⟩
    have m2 : (-Complex.I / 2 : ℂ) • (X - star X) ∈ H := (hHs _).2
      ⟨P.smul_mem _ (P.sub_mem hX' (hP X hX')), by
        rw [star_smul, star_sub, star_star, ← neg_sub X, smul_neg, ← neg_smul]
        congr 1; simp [neg_div]⟩
    refine ⟨(⟨_, m1⟩, ⟨_, m2⟩), Subtype.ext ?_⟩
    rw [hf]
    show (1 / 2 : ℂ) • (X + star X) + Complex.I • ((-Complex.I / 2 : ℂ) • (X - star X)) = X
    rw [smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg], ← smul_add]
    rw [show X + star X + (X - star X) = (2 : ℂ) • X by rw [two_smul]; abel, smul_smul]
    norm_num
  have e := (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq
  rw [Module.finrank_prod] at e
  have e2 : Module.finrank ℝ (P.restrictScalars ℝ) = 2 * Module.finrank ℂ P :=
    finrank_real_of_complex P
  omega

theorem hRank_eq {D F : Type} [Fintype D] [AddCommGroup F] [Module ℂ F]
    (M : Matrix D D ℂ →ₗ[ℂ] F) (h : ∀ X, M X = 0 → M (star X) = 0) : hRank M = cRank M := by
  classical
  unfold hRank cRank
  letI : Module ℝ F := Module.complexToReal F
  set H := selfAdjoint.submodule ℝ (Matrix D D ℂ) with hH
  let L : H →ₗ[ℝ] F := (M.restrictScalars ℝ).comp H.subtype
  have e1 := L.finrank_range_add_finrank_ker
  have r1 : LinearMap.range L = H.map (M.restrictScalars ℝ) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have r2 : (LinearMap.ker L).map H.subtype = (LinearMap.ker M).restrictScalars ℝ ⊓ H := by
    ext X
    constructor
    · rintro ⟨⟨Y, hY⟩, h1, rfl⟩; exact ⟨h1, hY⟩
    · rintro ⟨h1, hY⟩; exact ⟨⟨X, hY⟩, h1, rfl⟩
  have r3 := Submodule.finrank_map_subtype_eq H (LinearMap.ker L)
  rw [r2, finrank_herm _ h] at r3
  have r4 := finrank_herm (⊤ : Submodule ℂ (Matrix D D ℂ)) fun _ _ => trivial
  have r5 : (⊤ : Submodule ℂ (Matrix D D ℂ)).restrictScalars ℝ ⊓ H = H := by
    ext X; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  rw [r5, finrank_top] at r4
  have e2 := M.finrank_range_add_finrank_ker
  rw [r1] at e1
  omega

/-! ### Signs and characters -/

/-- `(-1)^c`. -/
noncomputable def sg (c : ZMod 2) : ℂ := (-1) ^ c.val

theorem sg_zero : sg 0 = 1 := by simp [sg]

theorem sg_add (c d : ZMod 2) : sg (c + d) = sg c * sg d := by
  have h : ∀ c d : ZMod 2, (c + d).val % 2 = (c.val + d.val) % 2 := by decide
  unfold sg
  rw [← pow_add, ← Nat.div_add_mod (c + d).val 2, ← Nat.div_add_mod (c.val + d.val) 2, h c d]
  simp [pow_add, pow_mul]

theorem sg_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sg_add, ih]

theorem sg_test (z : ZMod 2) : ∑ c : ZMod 2, sg (c * z) = if z = 0 then 2 else 0 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h2, Finset.sum_pair (by decide)]
  rcases h z with rfl | rfl
  · simp [sg_zero]; norm_num
  · have : sg 1 = -1 := by simp [sg, ZMod.val_one]
    simp [sg_zero, this]

/-- Fourier inversion for the indicator of a word on finitely many sites. -/
theorem sg_indicator {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ZMod 2) :
    ∑ a : ι → ZMod 2, sg (∑ i, a i * z i) = if z = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  simp only [sg_sum]
  rw [← Fintype.prod_sum fun i (c : ZMod 2) => sg (c * z i)]
  simp only [sg_test]
  by_cases h : z = 0
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

variable {n : ℕ}

/-- The character `x ↦ (-1)^{a·x}`. -/
noncomputable def chi (V : Submodule (ZMod 2) (Wd n)) (a : Wd n) : AddChar V ℂ where
  toFun x := sg (∑ i, a i * x.1 i)
  map_zero_eq_one' := by simp [sg_zero]
  map_add_eq_mul' x y := by
    rw [← sg_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      show a i * (x.1 i + y.1 i) = _
      rw [mul_add]

theorem chi_apply (V : Submodule (ZMod 2) (Wd n)) (a : Wd n) (x : V) :
    chi V a x = sg (∑ i, a i * x.1 i) := rfl

theorem goodChars_eq (V : Submodule (ZMod 2) (Wd n)) (k : ℕ) (b : Wd n) :
    goodChars V k b = chi V '' {a | jointWt a b ≤ k} := by
  ext χ
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, by ext x; rw [h x]; rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, fun x => rfl⟩

/-! ### The kernel of the marginals -/

theorem zmod2_eq_add {x y b : ZMod 2} : y = x + b ↔ b = x + y := by
  revert x y b; decide

open Classical in
theorem codeMarg_apply (V : Submodule (ZMod 2) (Wd n)) (S : Finset (Fin n)) (X : Matrix V V ℂ)
    (u v : S → ZMod 2) : codeMarg V S X u v = ∑ x : V, ∑ y : V,
      if (∀ i : S, x.1 i = u i) ∧ (∀ i : S, y.1 i = v i) ∧ ∀ i ∉ S, x.1 i = y.1 i
      then X x y else 0 := by
  unfold codeMarg
  rw [Matrix.of_apply]

/-- The shift `y = x + b` inside a code. -/
theorem sum_shift (V : Submodule (ZMod 2) (Wd n)) [Fintype V] (f : V → V → ℂ) :
    ∑ x : V, ∑ y : V, f x y = ∑ b : V, ∑ x : V, f x (x + b) := by
  rw [Finset.sum_comm (f := fun b x => f x (x + b))]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft x) fun y => f x y).symm

open Classical in
theorem ker_marg (V : Submodule (ZMod 2) (Wd n)) (k : ℕ) (X : Matrix V V ℂ) :
    (∀ S : Finset (Fin n), S.card ≤ k → codeMarg V S X = 0) ↔
      ∀ b : V, ∀ χ ∈ goodChars V k b.1, ∑ x : V, χ x * X x (x + b) = 0 := by
  constructor
  · rintro h b χ hχ
    rw [goodChars_eq] at hχ
    obtain ⟨a, ha, rfl⟩ := hχ
    set S : Finset (Fin n) := Finset.univ.filter fun i => a i ≠ 0 ∨ b.1 i ≠ 0 with hS
    have hoff : ∀ i ∉ S, a i = 0 ∧ b.1 i = 0 := by
      intro i hi
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hi
      exact hi
    have hm := h S ha
    have key : ∑ u : S → ZMod 2, sg (∑ i, a i.1 * u i) * codeMarg V S X u (fun i => u i + b.1 i) =
        ∑ x : V, chi V a x * X x (x + b) := by
      simp only [codeMarg_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single (x + b)]
      · rw [Finset.sum_eq_single fun i : S => x.1 i]
        · rw [if_pos ⟨fun _ => rfl, fun _ => rfl, fun i hi => by
            show x.1 i = x.1 i + b.1 i
            rw [(hoff i hi).2, add_zero]⟩, chi_apply]
          congr 2
          rw [Finset.sum_coe_sort S fun i => a i * x.1 i]
          exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
            rw [(hoff i hi).1, zero_mul]
        · intro u _ hu
          rw [if_neg, mul_zero]
          rintro ⟨h1, -⟩
          exact hu (funext fun i => (h1 i).symm)
        · simp
      · intro y _ hy
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [if_neg, mul_zero]
        rintro ⟨h1, h2, h3⟩
        apply hy
        apply Subtype.ext
        funext i
        show y.1 i = x.1 i + b.1 i
        by_cases hi : i ∈ S
        · rw [h2 ⟨i, hi⟩, h1 ⟨i, hi⟩]
        · rw [← h3 i hi, (hoff i hi).2, add_zero]
      · simp
    rw [← key]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hm]; simp
  · intro h S hS
    ext u v
    rw [codeMarg_apply, sum_shift]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (∀ i ∉ S, b.1 i = 0) ∧ ∀ i : S, v i = u i + b.1 i
    · obtain ⟨hb1, hb2⟩ := hb
      let ex : (S → ZMod 2) → Wd n := fun a i => if hi : i ∈ S then a ⟨i, hi⟩ else 0
      have hex : ∀ (a : S → ZMod 2) (x : Wd n), ∑ i, ex a i * x i = ∑ i : S, a i * x i := by
        intro a x
        rw [← Finset.sum_subset (Finset.subset_univ S) (by
          intro i _ hi; simp [ex, hi]), ← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun i _ => by simp [ex]
      have hgood : ∀ a, ∑ x : V, chi V (ex a) x * X x (x + b) = 0 := by
        intro a
        refine h b _ ?_
        rw [goodChars_eq]
        refine ⟨ex a, le_trans (Finset.card_le_card ?_) hS, rfl⟩
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hiS
        rcases hi with h1 | h1
        · exact h1 (by simp [ex, hiS])
        · exact h1 (hb1 i hiS)
      have hcond : ∀ x : V, (if (∀ i : S, x.1 i = u i) ∧ (∀ i : S, (x + b).1 i = v i) ∧
          ∀ i ∉ S, x.1 i = (x + b).1 i then X x (x + b) else 0) =
          ((2 : ℂ) ^ Fintype.card S)⁻¹ * ∑ a : S → ZMod 2, sg (∑ i, a i * u i) *
            (chi V (ex a) x * X x (x + b)) := by
        intro x
        have hi := sg_indicator fun i : S => x.1 i + u i
        have e1 : ∀ a : S → ZMod 2, sg (∑ i, a i * u i) * (chi V (ex a) x * X x (x + b)) =
            sg (∑ i : S, a i * (x.1 i + u i)) * X x (x + b) := by
          intro a
          rw [chi_apply, hex, ← mul_assoc, ← sg_add, ← Finset.sum_add_distrib]
          congr 3
          funext i; ring
        simp only [e1]
        rw [← Finset.sum_mul, hi]
        have e2 : ∀ c d : ZMod 2, c + d = 0 ↔ c = d := by decide
        by_cases hx : ∀ i : S, x.1 i = u i
        · rw [if_pos ⟨hx, fun i => by
            show x.1 i + b.1 i = v i
            rw [hb2, hx], fun i hi => by
            show x.1 i = x.1 i + b.1 i
            rw [hb1 i hi, add_zero]⟩, if_pos (show (fun i : S => x.1 i + u i) = 0 from
            funext fun i => (e2 _ _).2 (hx i))]
          field_simp
        · rw [if_neg fun h => hx h.1, if_neg (show ¬ (fun i : S => x.1 i + u i) = 0 from
            fun h => hx fun i => (e2 _ _).1 (congrFun h i))]
          simp
      simp only [hcond]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.mul_sum, hgood, mul_zero, Finset.sum_const_zero]
    · refine Finset.sum_eq_zero fun x _ => if_neg ?_
      rintro ⟨h1, h2, h3⟩
      apply hb
      constructor
      · intro i hi
        have : x.1 i = x.1 i + b.1 i := h3 i hi
        simpa using this
      · intro i
        rw [← h2 i, ← h1 i]; rfl

end Nightfall.Realization
