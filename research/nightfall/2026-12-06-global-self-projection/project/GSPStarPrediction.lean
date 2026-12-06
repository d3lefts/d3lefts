import GSPExamples

namespace Nightfall.GSP.StarPrediction
open scoped BigOperators
open Finset

variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- Uniform actual original star registers; output is the first
coordinate of the original next state. -/
def success {C : Type} {Z : J → Type} (ec : V → C)
    (ea : (j : J) → V → Z j) (pred : C → ((j : J) → Z j) → V) : ℝ :=
  (∑ c : V, ∑ a : J → V,
    if pred (ec c) (fun j => ea j (a j)) = c + ∑ j,a j then 1 else 0) /
      ((Fintype.card V : ℝ) * Fintype.card (J → V))

def fill (j : J) (v : {i : J // i ≠ j} → V) (u : V) : J → V :=
  fun i => if h : i = j then u else v ⟨i,h⟩

def split (j : J) : (({i : J // i ≠ j} → V) × V) ≃ (J → V) where
  toFun x := fill j x.1 x.2
  invFun a := (fun i => a i.val,a j)
  left_inv x := by
    apply Prod.ext
    · funext i
      simp [fill,i.property]
    · simp [fill]
  right_inv a := by
    funext i
    by_cases h : i=j
    · subst i; simp [fill]
    · simp [fill,h]

theorem fill_sum (j : J) (v : {i : J // i ≠ j} → V) (u : V) :
    (∑ i,fill j v u i) = u + ∑ i,fill j v 0 i := by
  classical
  have h (i : J) : fill j v u i = (if i=j then u else 0) + fill j v 0 i := by
    by_cases hi : i=j <;> simp [fill,hi]
  rw [Finset.sum_congr rfl (fun i _ => h i),Finset.sum_add_distrib]
  simp

theorem labels_fill {Z : J → Type} (ea : (i : J) → V → Z i)
    (j : J) (v : {i : J // i ≠ j} → V) (u : V) :
    (fun i => ea i (fill j v u i)) =
    Function.update (fun i => ea i (fill j v 0 i)) j (ea j u) := by
  funext i
  by_cases h : i=j
  · subst i; simp [fill]
  · simp [fill,h,Function.update_of_ne h]

/-- Rewriting the average by its literal branch/context decomposition. -/
theorem success_split {C : Type} {Z : J → Type} (ec : V → C)
    (ea : (j : J) → V → Z j) (pred : C → ((j : J) → Z j) → V) (j : J) :
    success ec ea pred =
      (∑ c : V, ∑ v : {i : J // i ≠ j} → V, ∑ u : V,
        if pred (ec c) (fun i => ea i (fill j v u i)) =
          c + ∑ i,fill j v u i then 1 else 0) /
        ((Fintype.card V : ℝ) * Fintype.card ({i : J // i ≠ j} → V) * Fintype.card V) := by
  classical
  unfold success
  have h (c : V) :
      (∑ a : J → V, if pred (ec c) (fun i => ea i (a i)) =
        c + ∑ i,a i then (1:ℝ) else 0) =
      ∑ v : {i : J // i ≠ j} → V, ∑ u : V,
        if pred (ec c) (fun i => ea i (fill j v u i)) =
          c + ∑ i,fill j v u i then 1 else 0 := by
    rw [← Equiv.sum_comp (split (V := V) j)
      (fun a : J → V => if pred (ec c) (fun i => ea i (a i)) =
        c + ∑ i,a i then (1:ℝ) else 0),Fintype.sum_prod_type]
    rfl
  simp_rw [h]
  rw [Fintype.card_congr (split (V := V) j).symm,Fintype.card_prod,Nat.cast_mul]
  ring

theorem context_bound {C : Type} {Z : J → Type} [∀ j,Fintype (Z j)]
    (ec : V → C) (ea : (i : J) → V → Z i)
    (pred : C → ((i : J) → Z i) → V)
    (j : J) (c : V) (v : {i : J // i ≠ j} → V) :
    (∑ u : V, if pred (ec c) (fun i => ea i (fill j v u i)) =
      c + ∑ i,fill j v u i then (1:ℝ) else 0) ≤ Fintype.card (Z j) := by
  classical
  let guess : Z j → V := fun z =>
    pred (ec c) (Function.update (fun i => ea i (fill j v 0 i)) j z) -
      (c + ∑ i,fill j v 0 i)
  have he (u : V) :
      pred (ec c) (fun i => ea i (fill j v u i)) = c + ∑ i,fill j v u i ↔
        guess (ea j u) = u := by
    rw [labels_fill,fill_sum]
    change _ ↔ _ - (c + ∑ i,fill j v 0 i)=u
    rw [sub_eq_iff_eq_add]
    congr 1
    abel
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast Examples.correct_inputs_le (ea j) guess

theorem branch_bound {C : Type} {Z : J → Type} [∀ j,Fintype (Z j)]
    (ec : V → C) (ea : (i : J) → V → Z i)
    (pred : C → ((i : J) → Z i) → V) (j : J) :
    success ec ea pred ≤ (Fintype.card (Z j) : ℝ) / Fintype.card V := by
  classical
  rw [success_split ec ea pred j]
  let N : ℝ := Fintype.card V
  let M : ℝ := Fintype.card ({i : J // i ≠ j} → V)
  have hN : 0 < N := by unfold N; positivity
  have hM : 0 < M := by unfold M; positivity
  have hnum :
      (∑ c : V, ∑ v : {i : J // i ≠ j} → V, ∑ u : V,
        if pred (ec c) (fun i => ea i (fill j v u i)) =
          c + ∑ i,fill j v u i then (1:ℝ) else 0) ≤
        N * M * Fintype.card (Z j) := by
    calc
      _ ≤ ∑ _c : V, ∑ _v : {i : J // i ≠ j} → V, (Fintype.card (Z j):ℝ) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun v _ =>
          context_bound ec ea pred j c v
      _ = _ := by simp [N,M,Finset.sum_const,nsmul_eq_mul,mul_assoc]
  change _ / (N*M*N) ≤ (Fintype.card (Z j):ℝ)/N
  calc
    _ ≤ (N*M*Fintype.card (Z j))/(N*M*N) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp [hN.ne',hM.ne']

/-- Conditioning on arbitrary finite shared and private seed tuples.
The original uniform law does not depend on the seed. No restriction on
the seed-dependent center alphabet or the centralized decoder. -/
theorem randomized_branch_bound {R C : Type} [Fintype R] {Z : J → Type}
    [∀ j,Fintype (Z j)] (p : R → ℝ) (hp : ∀ r,0≤p r) (hp1 : ∑ r,p r=1)
    (ec : R → V → C) (ea : R → (j : J) → V → Z j)
    (pred : R → C → ((j : J) → Z j) → V) (j : J) :
    (∑ r,p r*success (ec r) (ea r) (pred r)) ≤
      (Fintype.card (Z j):ℝ)/Fintype.card V := by
  calc
    _ ≤ ∑ r,p r*((Fintype.card (Z j):ℝ)/Fintype.card V) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (branch_bound (ec r) (ea r) (pred r) j) (hp r)
    _ = _ := by rw [←Finset.sum_mul,hp1,one_mul]

theorem binary_star_budget {R C : Type} [Fintype R] {Z : J → Type}
    [∀ j,Fintype (Z j)] (n : ℕ) (b : J → ℕ)
    (hcard : ∀ j,Fintype.card (Z j)≤2^(b j))
    (p : R → ℝ) (hp : ∀ r,0≤p r) (hp1 : ∑ r,p r=1)
    (ec : R → (Fin n→ZMod 2) → C)
    (ea : R → (j : J) → (Fin n→ZMod 2) → Z j)
    (pred : R → C → ((j : J) → Z j) → (Fin n→ZMod 2)) :
    ∀ j, (∑ r,p r*success (ec r) (ea r) (pred r)) ≤
      ((2:ℝ)^(b j))/2^n := by
  intro j
  have h := randomized_branch_bound p hp hp1 ec ea pred j
  have hc : Fintype.card (Fin n→ZMod 2) = 2^n := by
    simp [Fintype.card_fun,ZMod.card]
  rw [hc,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard j) (by positivity))

end Nightfall.GSP.StarPrediction
