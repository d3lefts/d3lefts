import DRP6

/-! # Theorem 6.1 -/

open MeasureTheory Set Filter Topology
open scoped Matrix Kronecker ComplexOrder

namespace Nightfall.Realization

section Reg
variable {n : ℕ} {S Ref E : Type} [Fintype S] [DecidableEq S] [Fintype Ref] [DecidableEq Ref]
  [Fintype E] [DecidableEq E] {A : Fin n → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

theorem ext_apply (j : Fin n) (M : Matrix (S × A j) (S × A j) ℂ) (v : Joint S Ref A)
    (i : S × Ref × ∀ j, A j) : ext j M v i = ∑ s, ∑ x, M (i.1, i.2.2 j) (s, x) *
      v (s, i.2.1, Function.update i.2.2 j x) := rfl

theorem ext_mul (j : Fin n) (M N : Matrix (S × A j) (S × A j) ℂ) (v : Joint S Ref A) :
    ext j M (ext j N v) = ext j (M * N) v := by
  ext i
  simp only [ext_apply, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ s, ∑ s', ∑ x, ∑ y, M (i.1, i.2.2 j) (s, x) * (N (s, x) (s', y) *
        v (s', i.2.1, Function.update i.2.2 j y)) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s', ∑ s, ∑ y, ∑ x, M (i.1, i.2.2 j) (s, x) * (N (s, x) (s', y) *
        v (s', i.2.1, Function.update i.2.2 j y)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun x _ => by ring

theorem onReg_apply (j : Fin n) (B : Matrix (A j) (A j) ℂ) (v : Joint S Ref A)
    (i : S × Ref × ∀ j, A j) : ext j (onReg B) v i =
      ∑ x, B (i.2.2 j) x * v (i.1, i.2.1, Function.update i.2.2 j x) := by
  rw [ext_apply, Finset.sum_eq_single i.1]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [onReg, Matrix.kroneckerMap_apply]
  · intro s _ hs
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [onReg, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hs)]
  · simp

theorem onReg_mul {j : Fin n} (B C : Matrix (A j) (A j) ℂ) :
    (onReg B * onReg C : Matrix (S × A j) (S × A j) ℂ) = onReg (B * C) := by
  unfold onReg
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem onReg_comm {j k : Fin n} (hjk : j ≠ k) (B : Matrix (A j) (A j) ℂ)
    (C : Matrix (A k) (A k) ℂ) (v : Joint S Ref A) :
    ext j (onReg B) (ext k (onReg C) v) = ext k (onReg C) (ext j (onReg B) v) := by
  ext i
  simp only [onReg_apply, Function.update_of_ne hjk, Function.update_of_ne hjk.symm,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Function.update_comm hjk]; ring

theorem onReg_zero {j : Fin n} (v : Joint S Ref A) :
    ext j (onReg (0 : Matrix (A j) (A j) ℂ)) v = 0 := by
  ext i; rw [onReg_apply]; simp

variable {Q : ∀ j, E → Matrix (A j) (A j) ℂ}

theorem recP_succ (e : Fin n → E) {k : ℕ} (h : k < n) (v : Joint S Ref A) :
    recP Q e (k + 1) v = ext ⟨k, h⟩ (onReg (Q ⟨k, h⟩ (e ⟨k, h⟩))) (recP Q e k v) := by
  rw [recP, dif_pos h]; rfl

theorem recP_succ' (e : Fin n → E) {k : ℕ} (h : ¬ k < n) (v : Joint S Ref A) :
    recP Q e (k + 1) v = recP Q e k v := by rw [recP, dif_neg h]

theorem recP_comm (e : Fin n → E) (j : Fin n) (B : Matrix (A j) (A j) ℂ) :
    ∀ k ≤ j.1, ∀ v : Joint S Ref A,
      recP Q e k (ext j (onReg B) v) = ext j (onReg B) (recP Q e k v)
  | 0, _, _ => rfl
  | k + 1, hk, v => by
    have hkn : k < n := (Nat.lt_of_succ_le hk).trans j.2
    rw [recP_succ e hkn, recP_succ e hkn, recP_comm e j B k (Nat.le_of_succ_le hk),
      onReg_comm]
    intro h
    have := congrArg Fin.val h
    simp at this; omega

theorem recP_mul (hQ : ∀ j f g, Q j f * Q j g = if f = g then Q j f else 0) (e e' : Fin n → E) :
    ∀ k, ∀ v : Joint S Ref A,
      ((∀ i : Fin n, i.1 < k → e i = e' i) → recP Q e k (recP Q e' k v) = recP Q e' k v) ∧
      ((∃ i : Fin n, i.1 < k ∧ e i ≠ e' i) → recP Q e k (recP Q e' k v) = 0)
  | 0, v => ⟨fun _ => rfl, fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, v => by
    have ih := recP_mul hQ e e' k
    by_cases h : k < n
    · have e1 : recP Q e (k + 1) (recP Q e' (k + 1) v) =
          ext ⟨k, h⟩ (onReg (Q ⟨k, h⟩ (e ⟨k, h⟩) * Q ⟨k, h⟩ (e' ⟨k, h⟩)))
            (recP Q e k (recP Q e' k v)) := by
        rw [recP_succ e h, recP_succ e' h, recP_comm e ⟨k, h⟩ _ k le_rfl, ext_mul, onReg_mul]
      constructor
      · intro hee
        rw [e1, hQ, if_pos (hee ⟨k, h⟩ (Nat.lt_succ_self k)),
          (ih v).1 fun i hi => hee i (Nat.lt_succ_of_lt hi), recP_succ e' h,
          hee ⟨k, h⟩ (Nat.lt_succ_self k)]
      · rintro ⟨i, hi, hne⟩
        rw [e1]
        by_cases hk : e ⟨k, h⟩ = e' ⟨k, h⟩
        · have hik : i.1 < k := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
            · exact h1
            · exact absurd (by have : i = ⟨k, h⟩ := Fin.ext h1
                               rw [this]; exact hk) hne
          rw [(ih v).2 ⟨i, hik, hne⟩, map_zero]
        · rw [hQ, if_neg hk, onReg_zero]
    · rw [recP_succ' e h, recP_succ' e' h]
      exact ⟨fun hee => (ih v).1 fun i hi => hee i (Nat.lt_succ_of_lt hi),
        fun ⟨i, _, hne⟩ => (ih v).2 ⟨i, i.2.trans_le (not_lt.1 h), hne⟩⟩

/-- Recording one more outcome does not disturb the earlier record. -/
theorem recP_low (hQ : ∀ j f g, Q j f * Q j g = if f = g then Q j f else 0) (e e' : Fin n → E)
    (k : ℕ) (v : Joint S Ref A) :
    ((∀ i : Fin n, i.1 < k → e i = e' i) →
      recP Q e k (recP Q e' (k + 1) v) = recP Q e' (k + 1) v) ∧
    ((∃ i : Fin n, i.1 < k ∧ e i ≠ e' i) → recP Q e k (recP Q e' (k + 1) v) = 0) := by
  have ih := recP_mul hQ e e' k v
  by_cases h : k < n
  · rw [recP_succ e' h, recP_comm e ⟨k, h⟩ _ k le_rfl]
    exact ⟨fun h1 => by rw [ih.1 h1], fun h1 => by rw [ih.2 h1, map_zero]⟩
  · rw [recP_succ' e' h]; exact ih

/-- Summation over a register split off. -/
theorem sum_split (j : Fin n) (z : A j) (g : A j → (∀ j, A j) → ℂ) :
    ∑ a : ∀ j, A j, g (a j) (Function.update a j z) =
      ∑ y, ∑ a ∈ Finset.univ.filter fun a : ∀ j, A j => a j = z, g y a := by
  have h1 : ∑ a : ∀ j, A j, g (a j) (Function.update a j z) =
      ∑ y, ∑ a ∈ Finset.univ.filter fun a : ∀ j, A j => a j = y,
        g y (Function.update a j z) := by
    rw [← Finset.sum_fiberwise Finset.univ fun a : ∀ j, A j => a j]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  rw [h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_bij' (fun a _ => Function.update a j z) (fun a _ => Function.update a j y)
    ?_ ?_ ?_ ?_ ?_
  · intro a _; simp
  · intro a _; simp
  · intro a ha
    have := (Finset.mem_filter.1 ha).2
    simp [← this]
  · intro a ha
    have := (Finset.mem_filter.1 ha).2
    simp [← this]
  · intro a _; rfl

/-- The Gram matrix of a joint vector on the system. -/
noncomputable def redS (v : Joint S Ref A) : Matrix S S ℂ :=
  fun s s' => ∑ r, ∑ a, v (s, r, a) * star (v (s', r, a))

theorem instr_apply {j : Fin n} (z : A j) (U : Matrix (S × A j) (S × A j) ℂ)
    (B : Matrix (A j) (A j) ℂ) (hB : Bᴴ = B) (σ : Matrix S S ℂ) (s s' : S) :
    instr z U B σ s s' = ∑ y, ∑ s₁, ∑ s₂,
      (onReg B * U : Matrix (S × A j) (S × A j) ℂ) (s, y) (s₁, z) * σ s₁ s₂ *
        star ((onReg B * U : Matrix (S × A j) (S × A j) ℂ) (s', y) (s₂, z)) := by
  have h1 : (onReg B : Matrix (S × A j) (S × A j) ℂ)ᴴ = onReg B := by
    unfold onReg
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hB]
  unfold instr
  refine Finset.sum_congr rfl fun y _ => ?_
  set W : Matrix (S × A j) (S × A j) ℂ := onReg B * U with hW
  have h2 : W * (σ ⊗ₖ Matrix.single z z (1 : ℂ) : Matrix (S × A j) (S × A j) ℂ) * Uᴴ * onReg B =
      W * (σ ⊗ₖ Matrix.single z z (1 : ℂ) : Matrix (S × A j) (S × A j) ℂ) * Wᴴ := by
    rw [hW, Matrix.conjTranspose_mul, h1]; simp only [Matrix.mul_assoc]
  rw [h2, Matrix.mul_apply]
  have h3 : ∀ p : S × A j, (W * (σ ⊗ₖ Matrix.single z z (1 : ℂ) :
      Matrix (S × A j) (S × A j) ℂ)) (s, y) p =
        if p.2 = z then ∑ s₁, W (s, y) (s₁, z) * σ s₁ p.1 else 0 := by
    rintro ⟨s₂, x⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hx : x = z
    · subst hx
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · rw [if_neg hx]
      refine Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg fun h => hx h.2.symm]; simp
  simp only [h3, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun s₁ s₂ => W (s, y) (s₁, z) * σ s₁ s₂ * star (W (s', y) (s₂, z)))]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [Finset.sum_eq_single z]
  · rw [if_pos rfl, Finset.sum_mul]
  · intro x _ hx; rw [if_neg hx, zero_mul]
  · simp

/-- One stage on the vector level is the instrument on the system level. -/
theorem stage_step (j : Fin n) (z : A j) (U : Matrix (S × A j) (S × A j) ℂ)
    (B : Matrix (A j) (A j) ℂ) (hB : Bᴴ = B) (v : Joint S Ref A)
    (hv : ∀ s r a, a j ≠ z → v (s, r, a) = 0) :
    redS (ext j (onReg B * U) v) = instr z U B (redS v) := by
  ext s s'
  rw [instr_apply z U B hB]
  set W : Matrix (S × A j) (S × A j) ℂ := onReg B * U with hW
  have h1 : ∀ s r a, ext j W v (s, r, a) =
      ∑ s₁, W (s, a j) (s₁, z) * v (s₁, r, Function.update a j z) := by
    intro s r a
    rw [ext_apply]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_eq_single z]
    · intro x _ hx
      rw [hv s₁ r (Function.update a j x) (by rw [Function.update_self]; exact hx), mul_zero]
    · simp
  have h2 : ∀ r, ∑ a, ext j W v (s, r, a) * star (ext j W v (s', r, a)) =
      ∑ y, ∑ a, (∑ s₁, W (s, y) (s₁, z) * v (s₁, r, a)) *
        star (∑ s₂, W (s', y) (s₂, z) * v (s₂, r, a)) := by
    intro r
    simp only [h1]
    rw [sum_split j z fun y a => (∑ s₁, W (s, y) (s₁, z) * v (s₁, r, a)) *
        star (∑ s₂, W (s', y) (s₂, z) * v (s₂, r, a))]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    have hz : a j ≠ z := fun h => ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    simp only [hv _ r a hz, mul_zero, Finset.sum_const_zero, zero_mul]
  show ∑ r, ∑ a, ext j W v (s, r, a) * star (ext j W v (s', r, a)) = _
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [redS, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  calc ∑ r, ∑ a, ∑ s₁, ∑ s₂, W (s, y) (s₁, z) * v (s₁, r, a) *
        (star (W (s', y) (s₂, z)) * star (v (s₂, r, a)))
      = ∑ r, ∑ s₁, ∑ s₂, ∑ a, W (s, y) (s₁, z) * v (s₁, r, a) *
        (star (W (s', y) (s₂, z)) * star (v (s₂, r, a))) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_comm
    _ = ∑ s₁, ∑ s₂, ∑ r, ∑ a, W (s, y) (s₁, z) * v (s₁, r, a) *
        (star (W (s', y) (s₂, z)) * star (v (s₂, r, a))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by ring

theorem redS_trace (v : Joint S Ref A) : (redS v).trace = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
  exact Complex.mul_conj' _

theorem redS_pos (v : Joint S Ref A) : (redS v).PosSemidef := by
  let V : Matrix S (Ref × ∀ j, A j) ℂ := fun s i => v (s, i)
  have : redS v = V * Vᴴ := by
    ext s s'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; rfl
  rw [this]
  exact Matrix.posSemidef_self_mul_conjTranspose V

end Reg

section Compose
variable {n : ℕ} {S E : Type} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
  {A : Fin n → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] (z : ∀ j, A j)
  (U : ∀ j : Fin n, (Fin n → E) → Matrix (S × A j) (S × A j) ℂ)
  (Q : ∀ j, E → Matrix (A j) (A j) ℂ) (e : Fin n → E)

theorem instr_smul {j : Fin n} (z : A j) (U : Matrix (S × A j) (S × A j) ℂ)
    (B : Matrix (A j) (A j) ℂ) (c : ℂ) (σ : Matrix S S ℂ) :
    instr z U B (c • σ) = c • instr z U B σ := by
  ext s s'
  show instr z U B (c • σ) s s' = c * instr z U B σ s s'
  unfold instr
  simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]

theorem compose_smul (k : ℕ) (c : ℂ) (σ : Matrix S S ℂ) :
    ∀ m, compose z U Q e k (c • σ) m = c • compose z U Q e k σ m
  | 0 => rfl
  | m + 1 => by
    simp only [compose]
    split_ifs
    · rw [compose_smul k c σ m, instr_smul]
    · exact compose_smul k c σ m

theorem compose_add (σ : Matrix S S ℂ) (k : ℕ) :
    ∀ m, compose z U Q e k (compose z U Q e 0 σ k) m = compose z U Q e 0 σ (k + m)
  | 0 => rfl
  | m + 1 => by
    have ih := compose_add σ k m
    show compose z U Q e k _ (m + 1) = compose z U Q e 0 σ ((k + m) + 1)
    unfold compose
    by_cases h : k + m < n
    · have h' : 0 + (k + m) < n := by omega
      have hf : (⟨0 + (k + m), h'⟩ : Fin n) = ⟨k + m, h⟩ := Fin.ext (Nat.zero_add _)
      rw [dif_pos h, dif_pos h', ih, hf]
    · rw [dif_neg h, dif_neg (by omega), ih]

end Compose

/-! ### The protocol -/

section Protocol
variable {n : ℕ} {S Ref E Ω : Type} [Fintype S] [DecidableEq S] [Fintype Ref] [DecidableEq Ref]
  [Fintype E] [DecidableEq E] {A : Fin n → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
  [MeasurableSpace Ω] (P : StableProtocol S Ref E Ω A)

/-- The joint state at the start of stage `k` (at the end of the protocol for `k = n`). -/
noncomputable def StableProtocol.Φ : ℕ → Joint S Ref A
  | 0 => WithLp.toLp 2 fun i => if i.2.2 = P.z then P.Ψ (i.1, i.2.1) else 0
  | k + 1 => if h : k < n then (P.stage ⟨k, h⟩).ψ (P.stage ⟨k, h⟩).T else StableProtocol.Φ k

theorem StableProtocol.start_eq : ∀ k (h : k < n), (P.stage ⟨k, h⟩).ψ 0 = P.Φ k
  | 0, h => P.start h
  | k + 1, h => by
    rw [P.next k h, Φ, dif_pos (Nat.lt_of_succ_lt h)]

/-- The unnormalized branch vector after `k` recorded outcomes. -/
noncomputable def StableProtocol.br (e : Fin n → E) (k : ℕ) : Joint S Ref A :=
  recP P.Q e k (P.Φ k)

theorem StableProtocol.br_succ (e : Fin n → E) (k : ℕ) (h : k < n) :
    P.br e (k + 1) = ext ⟨k, h⟩ (onReg (P.Q ⟨k, h⟩ (e ⟨k, h⟩)) * P.U ⟨k, h⟩ e) (P.br e k) := by
  unfold StableProtocol.br
  rw [recP_succ e h, StableProtocol.Φ, dif_pos h, P.acts ⟨k, h⟩ e, P.start_eq k h, ext_mul]

theorem StableProtocol.br_fresh (e : Fin n → E) : ∀ k ≤ n, ∀ (i : Fin n), k ≤ i.1 →
    ∀ s r (a : ∀ j, A j), a i ≠ P.z i → P.br e k (s, r, a) = 0
  | 0, _, i, _, s, r, a, ha => by
    show (if a = P.z then P.Ψ (s, r) else 0) = 0
    rw [if_neg fun h => ha (by rw [h])]
  | k + 1, hk, i, hi, s, r, a, ha => by
    rw [P.br_succ e k hk, ext_apply]
    refine Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun x _ => ?_
    have hne : i ≠ ⟨k, hk⟩ := fun h => by
      have := congrArg Fin.val h
      simp at this; omega
    rw [StableProtocol.br_fresh e k (Nat.le_of_succ_le hk) i (Nat.le_of_succ_le hi), mul_zero]
    show Function.update a ⟨k, hk⟩ x i ≠ P.z i
    rw [Function.update_of_ne hne]; exact ha

theorem StableProtocol.br_red (e : Fin n → E) : ∀ k ≤ n, redS (P.br e k) = P.comp e k
  | 0, _ => by
    ext s s'
    show ∑ r, ∑ a : ∀ j, A j, (if a = P.z then P.Ψ (s, r) else 0) *
      star (if a = P.z then P.Ψ (s', r) else 0) = ∑ r, P.Ψ (s, r) * star (P.Ψ (s', r))
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single P.z]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  | k + 1, hk => by
    rw [P.br_succ e k hk, stage_step ⟨k, hk⟩ (P.z ⟨k, hk⟩) _ _ (P.Q_herm _ _) _
      (P.br_fresh e k (Nat.le_of_succ_le hk) ⟨k, hk⟩ le_rfl),
      StableProtocol.br_red e k (Nat.le_of_succ_le hk)]
    show _ = compose P.z P.U P.Q e 0 P.ρ (k + 1)
    simp only [compose, Nat.zero_add]
    rw [dif_pos hk]; rfl

theorem StableProtocol.refine_low (j : Fin n) (e : Fin n → E) (c : P.𝒞 j) (v : Joint S Ref A) :
    ((∀ i : Fin n, i < j → e i = P.lab j c i) →
      recP P.Q e j ((P.stage j).R.P c v) = (P.stage j).R.P c v) ∧
    ((∃ i : Fin n, i < j ∧ e i ≠ P.lab j c i) → recP P.Q e j ((P.stage j).R.P c v) = 0) := by
  have h := recP_low P.Q_mul e (P.lab j c) j.1 ((P.stage j).R.P c v)
  rw [P.refines] at h
  exact h

/-- Labels with different prior records exchange no traffic. -/
theorem StableProtocol.no_traffic (j : Fin n) {r : ℝ} (hr : r ∈ Icc 0 (P.stage j).T)
    {c d : P.𝒞 j} (h : ∃ i < j, P.lab j d i ≠ P.lab j c i) : (P.stage j).F c d r = 0 := by
  have hcd : c ≠ d := by rintro rfl; obtain ⟨i, _, hi⟩ := h; exact hi rfl
  refine (P.stage j).no_cross hr hcd (fun x => ?_)
    (P.residual j r hr c d (by obtain ⟨i, hi, hi'⟩ := h; exact ⟨i, hi, Ne.symm hi'⟩))
  set y := (P.stage j).Ham r ((P.stage j).R.P d x) with hy
  -- the image stays in the record sector of `d`
  have h1 : recP P.Q (P.lab j d) j y = y := by
    rw [hy, ← P.commute, (P.refine_low j (P.lab j d) d x).1 fun _ _ => rfl]
  have h2 : y = ∑ b, recP P.Q (P.lab j d) j ((P.stage j).R.P b y) := by
    rw [← map_sum, (P.stage j).R.complete, h1]
  rw [h2, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : ∀ i : Fin n, i < j → P.lab j d i = P.lab j b i
  · rw [(P.refine_low j (P.lab j d) b y).1 hb]
    refine (P.stage j).R.orth c b ?_ y
    rintro rfl
    obtain ⟨i, hi, hi'⟩ := h
    exact hi' (hb i hi)
  · push_neg at hb
    rw [(P.refine_low j (P.lab j d) b y).2 hb, map_zero]

theorem StableProtocol.persist (j : Fin n) : ∀ᵐ ω ∂P.μ, ∀ t ∈ Icc 0 (P.stage j).T, ∀ i < j,
    P.lab j ((P.stage j).X t ω) i = P.lab j ((P.stage j).X 0 ω) i := by
  classical
  set M := P.stage j with hM
  haveI := M.prob
  let Sec : P.𝒞 j → Finset (P.𝒞 j) := fun c =>
    Finset.univ.filter fun d => ∀ i < j, P.lab j d i = P.lab j c i
  have h0T : (0:ℝ) ≤ M.T := M.coh.time.le
  have hz : ∀ c, M.μ ({ω | M.X 0 ω ∈ Sec c} ∩ {ω | ∃ s ∈ Icc 0 M.T, M.X s ω ∉ Sec c}) = 0 := by
    intro c
    have h1 := M.jump.exit_le (fun a b _ => M.q_nonneg a b) (Sec c) (t := M.T) ⟨h0T, le_rfl⟩
    have h2 : ∫ r in (0:ℝ)..M.T, cross (rateOf M.F fun c t => bornW M.R (M.ψ t) c) M.μ M.X (Sec c) r
        = ∫ _r in (0:ℝ)..M.T, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le h0T] at hr
      refine (M.cross_eq (Sec c) hr).trans ?_
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      refine P.no_traffic j hr ?_
      have ha' : ¬ ∀ i < j, P.lab j a i = P.lab j c i := by simpa [Sec] using ha
      have hb' : ∀ i < j, P.lab j b i = P.lab j c i := by simpa [Sec] using hb
      push_neg at ha'
      obtain ⟨i, hi, hi'⟩ := ha'
      exact ⟨i, hi, by rw [hb' i hi]; exact Ne.symm hi'⟩
    have h3 : M.μ.real ({ω | M.X 0 ω ∈ Sec c} ∩ {ω | ∃ s ∈ Icc 0 M.T, M.X s ω ∉ Sec c}) = 0 := by
      refine le_antisymm (h1.trans (le_of_eq ?_)) measureReal_nonneg
      refine h2.trans ?_
      simp
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h3
  have hall : ∀ᵐ ω ∂M.μ, ∀ c, ω ∉ {ω | M.X 0 ω ∈ Sec c} ∩ {ω | ∃ s ∈ Icc 0 M.T, M.X s ω ∉ Sec c} :=
    ae_all_iff.2 fun c => measure_eq_zero_iff_ae_notMem.1 (hz c)
  rw [show M.μ = P.μ from P.stage_μ j] at hall
  filter_upwards [hall] with ω hω t ht i hi
  have h1 := hω (M.X 0 ω)
  have h2 : M.X t ω ∈ Sec (M.X 0 ω) := by
    by_contra h
    exact h1 ⟨by simp [Sec], t, ht, h⟩
  have h3 : ∀ i < j, P.lab j (M.X t ω) i = P.lab j (M.X 0 ω) i := by simpa [Sec] using h2
  exact h3 i hi

/-- Records persist through all later stages. -/
theorem StableProtocol.carry : ∀ k (hk : k < n), ∀ᵐ ω ∂P.μ, ∀ i : Fin n, i.1 ≤ k →
    P.lab ⟨k, hk⟩ ((P.stage ⟨k, hk⟩).X (P.stage ⟨k, hk⟩).T ω) i = P.outcome i ω
  | 0, hk => Eventually.of_forall fun ω i hi => by
    obtain rfl : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.1 hi)
    rfl
  | k + 1, hk => by
    filter_upwards [StableProtocol.carry k (Nat.lt_of_succ_lt hk), P.handover k hk,
      P.persist ⟨k + 1, hk⟩] with ω h1 h2 h3 i hi
    rcases Nat.lt_or_ge i.1 (k + 1) with hlt | hge
    · have hle : i.1 ≤ k := Nat.lt_succ_iff.1 hlt
      rw [h3 _ ⟨(P.stage ⟨k + 1, hk⟩).coh.time.le, le_rfl⟩ i hlt, h2 i hle, h1 i hle]
    · obtain rfl : i = ⟨k + 1, hk⟩ := Fin.ext (le_antisymm hi hge)
      rfl

/-- The Born weight of a terminal record sector. -/
theorem StableProtocol.sector (k : ℕ) (hk : k < n) (e : Fin n → E) :
    P.μ.real {ω | ∀ i : Fin n, i.1 ≤ k →
      P.lab ⟨k, hk⟩ ((P.stage ⟨k, hk⟩).X (P.stage ⟨k, hk⟩).T ω) i = e i} =
        ‖P.br e (k + 1)‖ ^ 2 := by
  classical
  set j : Fin n := ⟨k, hk⟩ with hj
  set M := P.stage j with hM
  haveI := M.prob
  let D : Set (P.𝒞 j) := {c | ∀ i : Fin n, i.1 ≤ k → P.lab j c i = e i}
  have hT : M.T ∈ Icc 0 M.T := ⟨M.coh.time.le, le_rfl⟩
  have h1 := M.jump.sum_pm MeasurableSet.univ M.T D
  rw [univ_inter] at h1
  rw [← P.stage_μ j]
  refine h1.trans ?_
  set ψ := M.ψ M.T with hψ
  have h2 : ∀ c, recP P.Q e (k + 1) (M.R.P c ψ) = if c ∈ D then M.R.P c ψ else 0 := by
    intro c
    have h3 := recP_mul P.Q_mul e (P.lab j c) (k + 1) (M.R.P c ψ)
    have h4 : recP P.Q (P.lab j c) (k + 1) (M.R.P c ψ) = M.R.P c ψ := P.refines j c ψ
    rw [h4] at h3
    split_ifs with hc
    · exact h3.1 fun i hi => (hc i (Nat.lt_succ_iff.1 hi)).symm
    · have hc' : ¬ ∀ i : Fin n, i.1 ≤ k → P.lab j c i = e i := hc
      push_neg at hc'
      obtain ⟨i, hi, hi'⟩ := hc'
      exact h3.2 ⟨i, Nat.lt_succ_of_le hi, Ne.symm hi'⟩
  have h5 : P.br e (k + 1) = ∑ c, if c ∈ D then M.R.P c ψ else 0 := by
    unfold StableProtocol.br
    rw [StableProtocol.Φ, dif_pos hk]
    show recP P.Q e (k + 1) ψ = _
    conv_lhs => rw [← M.R.complete ψ, map_sum]
    exact Finset.sum_congr rfl fun c _ => h2 c
  rw [← bornW_sum M.R, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [bornW_eq, h5, map_sum, Finset.sum_eq_single c]
  · split_ifs
    · rw [M.R.idem, ← bornW_eq, pm_univ]; exact M.born hT c
    · simp
  · intro b _ hb
    split_ifs
    · exact M.R.orth c b (Ne.symm hb) ψ
    · simp
  · simp

theorem StableProtocol.law (e : Fin n → E) (k : ℕ) (hk : k ≤ n) :
    ((P.μ.real {ω | ∀ j : Fin n, j.1 < k → P.outcome j ω = e j} : ℝ) : ℂ) =
      (P.comp e k).trace := by
  haveI := P.prob
  rw [← P.br_red e k hk, redS_trace]
  congr 1
  cases k with
  | zero =>
    have : {ω : Ω | ∀ j : Fin n, j.1 < 0 → P.outcome j ω = e j} = univ := by ext; simp
    rw [this, probReal_univ]
    have h1 := congrArg Complex.re (redS_trace (P.br e 0))
    rw [Complex.ofReal_re, P.br_red e 0 hk] at h1
    rw [← h1]
    show 1 = (∑ s, ∑ r, P.Ψ (s, r) * star (P.Ψ (s, r))).re
    have h2 : ∑ s, ∑ r, P.Ψ (s, r) * star (P.Ψ (s, r)) = ((∑ i, ‖P.Ψ i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Fintype.sum_prod_type]; push_cast
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Complex.mul_conj' _
    rw [h2, P.unit]; simp
  | succ k =>
    rw [← P.sector k hk e]
    refine measureReal_congr ?_
    filter_upwards [P.carry k hk] with ω hω
    refine propext ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · rw [hω i hi]; exact h i (Nat.lt_succ_of_le hi)
    · rw [← hω i (Nat.lt_succ_iff.1 hi)]; exact h i (Nat.lt_succ_iff.1 hi)

theorem StableProtocol.outcome_meas (j : Fin n) (f : E) :
    MeasurableSet {ω | P.outcome j ω = f} := by
  haveI := (P.stage j).prob
  exact (P.stage j).jump.measSet (P.stage j).T {c | P.lab j c j = f}

end Protocol

theorem proof_6_1 : claim_6_1 := by
  intro n S Ref E Ω _ _ _ _ _ _ A _ _ _ P
  haveI := P.prob
  refine ⟨P.persist, fun e k hk => P.law e k hk, ?_, ?_⟩
  · have h1 : ∀ e : Fin n → E, (P.comp e n).trace =
        ((P.μ.real {ω | ∀ j : Fin n, P.outcome j ω = e j} : ℝ) : ℂ) := by
      intro e
      rw [← P.law e n le_rfl]
      congr 3; ext ω
      exact ⟨fun h j => h j j.2, fun h j _ => h j⟩
    simp only [h1]
    rw [← Complex.ofReal_sum, ← measureReal_biUnion_finset]
    · have : (⋃ e ∈ (Finset.univ : Finset (Fin n → E)),
          {ω | ∀ j : Fin n, P.outcome j ω = e j}) = univ := by
        ext ω
        simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_setOf_eq, mem_univ, iff_true]
        exact ⟨fun j => P.outcome j ω, fun _ => rfl⟩
      rw [this, probReal_univ]; simp
    · intro e _ e' _ hee
      refine Set.disjoint_left.2 fun ω h1 h2 => hee (funext fun j => ?_)
      exact (h1 j).symm.trans (h2 j)
    · intro e _
      have : {ω | ∀ j : Fin n, P.outcome j ω = e j} = ⋂ j, {ω | P.outcome j ω = e j} := by
        ext; simp
      rw [this]
      exact MeasurableSet.iInter fun j => P.outcome_meas j _
  · intro e k hk hpos σ
    have hl := P.law e k hk
    set p := P.μ.real {ω | ∀ j : Fin n, j.1 < k → P.outcome j ω = e j} with hp
    have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    have hσ : σ = ((p⁻¹ : ℝ) : ℂ) • P.comp e k := by
      show ((P.comp e k).trace)⁻¹ • P.comp e k = _
      rw [← hl, Complex.ofReal_inv]
    refine ⟨?_, ?_, ?_⟩
    · rw [hσ, ← P.br_red e k hk]
      exact (redS_pos _).smul (by exact_mod_cast (inv_pos.2 hpos).le)
    · rw [hσ, Matrix.trace_smul, ← hl, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    · rw [hσ, compose_smul]
      show _ = (((p⁻¹ : ℝ) : ℂ) • compose P.z P.U P.Q e k (compose P.z P.U P.Q e 0 P.ρ k)
        (n - k)).trace
      rw [compose_add, Nat.add_sub_cancel' hk, Matrix.trace_smul]
      have h2 := P.law e n le_rfl
      have h3 : {ω | ∀ j : Fin n, j.1 < n → P.outcome j ω = e j} =
          {ω | ∀ j : Fin n, P.outcome j ω = e j} := by
        ext ω; exact ⟨fun h j => h j j.2, fun h j _ => h j⟩
      rw [h3] at h2
      show _ = _ • (P.comp e n).trace
      rw [← h2, smul_eq_mul, ← Complex.ofReal_mul]
      congr 1
      rw [div_eq_inv_mul]

end Nightfall.Realization
