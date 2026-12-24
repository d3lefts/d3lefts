import DRS4

/-! # Section 4: proofs -/

namespace Nightfall.Realization

section Pred
variable {E V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (T : E → V →ₗ[ℝ] V) (O : V →ₗ[ℝ] W)

theorem mem_predKer {x : V} : x ∈ predKer T O ↔ ∀ w, O (wordMap T w x) = 0 := by
  simp [predKer]

theorem predKer_step (e : E) {x : V} (hx : x ∈ predKer T O) : T e x ∈ predKer T O := by
  rw [mem_predKer] at hx ⊢
  intro w
  exact hx (e :: w)

theorem predKer_word (w : List E) : ∀ {x : V}, x ∈ predKer T O → wordMap T w x ∈ predKer T O := by
  induction w with
  | nil => intro x hx; exact hx
  | cons e w ih => intro x hx; exact ih (predKer_step T O e hx)

theorem predKer_le : predKer T O ≤ LinearMap.ker O := fun x hx =>
  (mem_predKer T O).1 hx []

end Pred

theorem proof_4_1 : claim_4_1 := by
  intro E V W _ _ _ _ T O
  refine ⟨⟨⟨fun e => ?_, predKer_le T O⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact predKer_step T O e hx
  · rintro S ⟨h1, h2⟩ x hx
    rw [mem_predKer]
    intro w
    have : ∀ w : List E, ∀ x ∈ S, wordMap T w x ∈ S := by
      intro w
      induction w with
      | nil => intro x hx; exact hx
      | cons e w ih => intro x hx; exact ih _ (h1 e ⟨x, hx, rfl⟩)
    exact h2 (this w x hx)
  · let T' : E → (V ⧸ predKer T O) →ₗ[ℝ] (V ⧸ predKer T O) := fun e =>
      (predKer T O).mapQ (predKer T O) (T e) fun x hx => predKer_step T O e hx
    let O' : (V ⧸ predKer T O) →ₗ[ℝ] W := (predKer T O).liftQ O (predKer_le T O)
    have hT : ∀ e x, T' e ((predKer T O).mkQ x) = (predKer T O).mkQ (T e x) := fun _ _ => rfl
    have hw : ∀ w x, wordMap T' w ((predKer T O).mkQ x) = (predKer T O).mkQ (wordMap T w x) := by
      intro w
      induction w with
      | nil => intro x; rfl
      | cons e w ih => intro x; exact ih (T e x)
    refine ⟨T', O', hT, fun _ => rfl, fun w x => by rw [hw]; rfl, fun u₀ => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
    · intro H x hx
      have := H [] x 0 (by simpa using hx)
      simpa [wordMap] using this
    · intro H w x y hxy
      have := H (predKer_word T O w hxy)
      rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at this
      exact this
    · intro H
      exact ⟨(predKer T O).liftQ u₀ H, fun w x => by rw [hw]; rfl⟩
    · rintro ℓ rfl x hx
      have := predKer_le T O hx
      rw [LinearMap.mem_ker] at this ⊢
      simp [this]

/-- The cone over a compact base is closed. -/
theorem isClosed_cone_of_base {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [T2Space E] (u : E → ℝ) (hu : Continuous u)
    (hlin : ∀ (a : ℝ) x, u (a • x) = a * u x) (B : Set E) (hB : IsCompact B)
    (h1 : ∀ b ∈ B, u b = 1) : IsClosed {y | ∃ a : ℝ, 0 ≤ a ∧ ∃ b ∈ B, y = a • b} := by
  have hcpt : ∀ R : ℝ, IsClosed ((fun p : ℝ × E => p.1 • p.2) '' (Set.Icc 0 R ×ˢ B)) := fun R =>
    ((isCompact_Icc.prod hB).image continuous_smul).isClosed
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have hopen : IsOpen {z | u z < u y + 1} := isOpen_lt hu continuous_const
  have h2 : y ∈ closure ({y | ∃ a : ℝ, 0 ≤ a ∧ ∃ b ∈ B, y = a • b} ∩ {z | u z < u y + 1}) := by
    rw [mem_closure_iff] at hy ⊢
    intro o ho hyo
    obtain ⟨z, hz, hzC⟩ := hy (o ∩ {z | u z < u y + 1}) (ho.inter hopen) ⟨hyo, by simp⟩
    exact ⟨z, hz.1, hzC, hz.2⟩
  have h3 : ({y | ∃ a : ℝ, 0 ≤ a ∧ ∃ b ∈ B, y = a • b} ∩ {z | u z < u y + 1}) ⊆
      (fun p : ℝ × E => p.1 • p.2) '' (Set.Icc 0 (u y + 1) ×ˢ B) := by
    rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hz⟩
    refine ⟨(a, b), ⟨⟨ha, ?_⟩, hb⟩, rfl⟩
    have : u (a • b) < u y + 1 := hz
    rw [hlin, h1 b hb, mul_one] at this
    exact this.le
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := closure_minimal h3 (hcpt _) h2
  exact ⟨a, ha.1, b, hb, rfl⟩

theorem proof_4_2 : claim_4_2 := by
  intro V _ _ _ C u₀ N hCc hCp hB hbase hN hCN
  have : IsClosed (N : Set V) := N.closed_of_finiteDimensional
  let u' : (V ⧸ N) →ₗ[ℝ] ℝ := N.liftQ u₀ hN
  have hu' : ∀ x, u' (N.mkQ x) = u₀ x := fun _ => rfl
  have hq : Continuous N.mkQ := by exact continuous_quot_mk
  have hB' : IsCompact (N.mkQ '' {x | x ∈ C ∧ u₀ x = 1}) := hB.image hq
  have hcone : N.mkQ '' (C : Set V) =
      {y | ∃ a : ℝ, 0 ≤ a ∧ ∃ b ∈ N.mkQ '' {x | x ∈ C ∧ u₀ x = 1}, y = a • b} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, b, hb, hb1, rfl⟩ := hbase x hx
      exact ⟨a, ha, _, ⟨b, ⟨hb, hb1⟩, rfl⟩, map_smul _ _ _⟩
    · rintro ⟨a, ha, _, ⟨b, ⟨hb, _⟩, rfl⟩, rfl⟩
      exact ⟨a • b, C.smul_mem (⟨a, ha⟩ : {c : ℝ // 0 ≤ c}) hb, map_smul _ _ _⟩
  have hbaseeq : {y | y ∈ N.mkQ '' (C : Set V) ∧ u' y = 1} = N.mkQ '' {x | x ∈ C ∧ u₀ x = 1} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h1⟩
      exact ⟨x, ⟨hx, h1⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h1⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, h1⟩
  refine ⟨u', hu', ?_, ?_, ?_, hbaseeq, hbaseeq ▸ hB', ?_, ?_⟩
  · rw [hcone]
    refine isClosed_cone_of_base u' u'.continuous_of_finiteDimensional
      (fun a x => by simp) _ hB' ?_
    rintro _ ⟨x, ⟨_, h1⟩, rfl⟩
    exact h1
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ a b ha hb
    exact ⟨a • x + b • y, C.add_mem (C.smul_mem (⟨a, ha⟩ : {c : ℝ // 0 ≤ c}) hx)
      (C.smul_mem (⟨b, hb⟩ : {c : ℝ // 0 ≤ c}) hy), by simp⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    have hs : x + x' ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero]
      show N.mkQ (x + x') = 0
      rw [map_add, h, add_neg_cancel]
    have h0 := hCN _ (C.add_mem hx hx') hs
    have : x = 0 := hCp x hx (by rwa [neg_eq_of_add_eq_zero_right h0])
    rw [this, map_zero]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, hb1, rfl⟩ := hbase x hx
    exact ⟨a, ha, _, ⟨b, hb, rfl⟩, hb1, map_smul _ _ _⟩
  · intro hgen v
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
    obtain ⟨x, hx, y, hy, rfl⟩ := hgen w
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, map_sub _ _ _⟩

theorem proof_4_3 : claim_4_3 := by
  intro V W₀ W₁ _ _ _ _ _ _ _ O₀ O₁ K₀ K₁
  refine ⟨?_, ?_⟩
  · let α : (V ⧸ (K₀ ⊓ K₁)) →ₗ[ℝ] (V ⧸ K₀) × (V ⧸ K₁) :=
      (K₀ ⊓ K₁).liftQ (K₀.mkQ.prod (-K₁.mkQ)) (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.prod_apply]
        have h0 : K₀.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx.1
        have h1 : K₁.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx.2
        simp [Pi.prod, h0, h1])
    let β : (V ⧸ K₀) × (V ⧸ K₁) →ₗ[ℝ] (V ⧸ (K₀ ⊔ K₁)) :=
      (Submodule.factor (le_sup_left : K₀ ≤ K₀ ⊔ K₁)).coprod
        (Submodule.factor (le_sup_right : K₁ ≤ K₀ ⊔ K₁))
    have hα : ∀ x, α ((K₀ ⊓ K₁).mkQ x) = (K₀.mkQ x, K₁.mkQ (-x)) := by
      intro x
      rw [map_neg]; rfl
    have hβ : ∀ u v, β (K₀.mkQ u, K₁.mkQ v) = (K₀ ⊔ K₁).mkQ (u + v) := by
      intro u v
      rw [map_add]; rfl
    refine ⟨α, β, hα, hβ, ?_, ?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [hα, Prod.mk_eq_zero, map_neg, neg_eq_zero] at hy
      exact (Submodule.Quotient.mk_eq_zero _).2
        ⟨(Submodule.Quotient.mk_eq_zero _).1 hy.1, (Submodule.Quotient.mk_eq_zero _).1 hy.2⟩
    · rintro ⟨y, z⟩
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [hβ]
      constructor
      · intro h
        obtain ⟨n₀, h0, n₁, h1, hs⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
        refine ⟨(K₀ ⊓ K₁).mkQ (u - n₀), ?_⟩
        rw [hα, Prod.mk.injEq]
        constructor
        · refine (Submodule.Quotient.eq _).2 ?_
          simpa using h0
        · refine (Submodule.Quotient.eq _).2 ?_
          have : -(u - n₀) - v = -n₁ := by
            have hv : v = n₀ + n₁ - u := by rw [hs]; abel
            rw [hv]; abel
          rw [this]
          exact K₁.neg_mem h1
      · rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
        rw [hα] at hy
        rw [← hβ, ← hy, hβ]
        simp
    · intro y
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      exact ⟨(K₀.mkQ x, K₁.mkQ 0), by rw [hβ, add_zero]⟩
  · have hker : LinearMap.ker (O₀.prod O₁) = K₀ ⊓ K₁ := LinearMap.ker_prod _ _
    have e0 := LinearMap.finrank_range_add_finrank_ker O₀
    have e1 := LinearMap.finrank_range_add_finrank_ker O₁
    have e01 := LinearMap.finrank_range_add_finrank_ker (O₀.prod O₁)
    rw [hker] at e01
    have q0 := Submodule.finrank_quotient_add_finrank ((K₀ ⊓ K₁).submoduleOf K₀)
    have q1 := Submodule.finrank_quotient_add_finrank ((K₀ ⊓ K₁).submoduleOf K₁)
    rw [(Submodule.submoduleOfEquivOfLe (inf_le_left : K₀ ⊓ K₁ ≤ K₀)).finrank_eq] at q0
    rw [(Submodule.submoduleOfEquivOfLe (inf_le_right : K₀ ⊓ K₁ ≤ K₁)).finrank_eq] at q1
    intro G L r₀₁ r₀ r₁
    simp only [G, L, r₀₁, r₀, r₁]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Nightfall.Realization
