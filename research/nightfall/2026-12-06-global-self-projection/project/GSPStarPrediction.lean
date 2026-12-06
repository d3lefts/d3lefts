import GSPExamples

namespace Nightfall.GSP.StarPrediction
open scoped BigOperators
open Finset

variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- Uniform actual original star registers; output is the first
coordinate of the original next state. -/
noncomputable def success {C : Type} {Z : J → Type} (ec : V → C)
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

section Prefix
variable {P T : Type} [AddCommGroup P] [AddCommGroup T]
  [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]

def prefixPredict (c : P × T) (z : J → P) : P × T :=
  c + ∑ i, (z i, (0:T))

/-- Exact prefix attainment, even conditional on every other branch.
The unretained part of one uniformly random branch gives exactly one
correct tail value for each prefix. -/
theorem prefix_context_count (j : J) (c : P×T)
    (v : {i : J // i≠j} → P×T) :
    (∑ u : P×T, if prefixPredict c (fun i => (fill j v u i).1) =
        c + ∑ i,fill j v u i then (1:ℝ) else 0) = Fintype.card P := by
  classical
  have hfst (a : J → P×T) : (∑ i,( (a i).1,(0:T))).1=(∑ i,a i).1 := by
    change (AddMonoidHom.fst P T) (∑ i,((a i).1,(0:T))) =
      (AddMonoidHom.fst P T) (∑ i,a i)
    rw [map_sum,map_sum]
    rfl
  have hzero (a : J → P×T) : (∑ i,((a i).1,(0:T))).2=0 := by
    change (AddMonoidHom.snd P T) (∑ i,((a i).1,(0:T)))=0
    rw [map_sum]
    simp
  have hcorrect (u : P×T) :
      prefixPredict c (fun i => (fill j v u i).1) = c+∑ i,fill j v u i ↔
      u.2=-(∑ i,fill j v (0:P×T) i).2 := by
    unfold prefixPredict
    constructor
    · intro h
      have hs := congrArg Prod.snd (add_left_cancel h)
      rw [hzero,fill_sum] at hs
      change (0:T)=u.2+(∑ i,fill j v (0:P×T) i).2 at hs
      calc
        _ = (u.2+(∑ i,fill j v (0:P×T) i).2)-(∑ i,fill j v (0:P×T) i).2 := by abel
        _ = _ := by rw [←hs]; simp
    · intro h
      apply congrArg (fun y : P×T => c+y)
      apply Prod.ext
      · exact hfst _
      · rw [hzero,fill_sum]
        change (0:T)=u.2+(∑ i,fill j v (0:P×T) i).2
        rw [h]
        simp
  simp_rw [hcorrect]
  rw [Fintype.sum_prod_type]
  simp

theorem prefix_attainment (j : J) :
    success (id : P×T → P×T) (fun (_ : J) (x : P×T) => x.1)
      prefixPredict = 1/(Fintype.card T:ℝ) := by
  classical
  rw [success_split _ _ _ j]
  simp only [id_eq,prefix_context_count]
  let N : ℝ := Fintype.card (P×T)
  let B : ℝ := Fintype.card P
  let C : ℝ := Fintype.card T
  let M : ℝ := Fintype.card ({i : J // i≠j} → P×T)
  have hN : 0<N := by unfold N; positivity
  have hB : 0<B := by unfold B; positivity
  have hC : 0<C := by unfold C; positivity
  have hM : 0<M := by unfold M; positivity
  have hprod : N=B*C := by simp [N,B,C,Fintype.card_prod,Nat.cast_mul]
  have he : (∑ _c : P×T,∑ _v : {i : J // i≠j} → P×T,
      (Fintype.card P:ℝ)) = N*M*B := by
    simp [N,M,B,Finset.sum_const,nsmul_eq_mul,mul_assoc]
  rw [he]
  change (N*M*B)/(N*M*N)=1/C
  rw [hprod]
  field_simp [hB.ne',hC.ne',hM.ne']

end Prefix

section Relabel
variable {U : Type} [Fintype U] [DecidableEq U] [AddCommGroup U]

/-- The uniform original word law is unchanged by a bijective
additive coordinate relabelling. -/
theorem success_relabel (e : V ≃+ U) {C : Type} {Z : J → Type}
    (ec : U → C) (ea : (j : J) → U → Z j)
    (pred : C → ((j : J) → Z j) → U) :
    success (ec ∘ e) (fun j x => ea j (e x)) (fun c z => e.symm (pred c z)) =
      success ec ea pred := by
  classical
  let E : (J→V) ≃ (J→U) :=
    {toFun := fun a i => e (a i)
     invFun := fun a i => e.symm (a i)
     left_inv := by intro a; funext i; simp
     right_inv := by intro a; funext i; simp}
  have he (c : V) (a : J→V) :
      e.symm (pred (ec (e c)) (fun i => ea i (e (a i))))=c+∑ i,a i ↔
      pred (ec (e c)) (fun i => ea i (E a i))=e c+∑ i,E a i := by
    constructor
    · intro h
      have hh := congrArg e h
      simpa [E,map_add,map_sum] using hh
    · intro h
      apply e.injective
      simpa [E,map_add,map_sum] using h
  unfold success
  simp only [Function.comp_apply]
  simp_rw [he]
  have hInner (c : V) :
      (∑ a : J→V, if pred (ec (e c)) (fun i => ea i (E a i)) =
        e c + ∑ i,E a i then (1:ℝ) else 0) =
      ∑ a : J→U, if pred (ec (e c)) (fun i => ea i (a i)) =
        e c + ∑ i,a i then 1 else 0 :=
    Equiv.sum_comp E (fun a : J→U => if pred (ec (e c)) (fun i => ea i (a i)) =
        e c + ∑ i,a i then (1:ℝ) else 0)
  simp_rw [hInner]
  have houter :
      (∑ x : V, ∑ a : J→U, if pred (ec (e x)) (fun i => ea i (a i)) =
        e x+∑ i,a i then (1:ℝ) else 0) =
      ∑ c : U, ∑ a : J→U, if pred (ec c) (fun i => ea i (a i)) =
        c+∑ i,a i then 1 else 0 := by
    exact Equiv.sum_comp e.toEquiv (fun c : U => ∑ a : J→U,
      if pred (ec c) (fun i => ea i (a i)) = c+∑ i,a i then (1:ℝ) else 0)
  rw [houter]
  rw [Fintype.card_congr e.toEquiv,Fintype.card_congr E]

end Relabel

/-- Actual binary coordinate splitting into the first b coordinates and
the remaining n-b coordinates; it is additive and bijective. -/
def binaryPrefixSplit (n b : ℕ) (hb : b≤n) :
    (Fin n→ZMod 2) ≃+ ((Fin b→ZMod 2) × (Fin (n-b)→ZMod 2)) := by
  let e : Fin b ⊕ Fin (n-b) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hb))
  exact
    { toFun := fun x => (fun i => x (e (.inl i)),fun i => x (e (.inr i)))
      invFun := fun p i => Sum.elim p.1 p.2 (e.symm i)
      left_inv := by
        intro x
        funext i
        change Sum.elim (fun k => x (e (.inl k))) (fun k => x (e (.inr k))) (e.symm i)=x i
        cases h : e.symm i with
        | inl k => simp only [Sum.elim_inl]; rw [←h,e.apply_symm_apply]
        | inr k => simp only [Sum.elim_inr]; rw [←h,e.apply_symm_apply]
      right_inv := by
        intro p
        apply Prod.ext <;> funext i <;> simp
      map_add' := by intro x y; rfl }

theorem binary_prefix_exact (j : J) (n b : ℕ) (hb : b≤n) :
    let e := binaryPrefixSplit n b hb
    let encode : (j : J) → (Fin n→ZMod 2) → (Fin b→ZMod 2) :=
      fun _ x => (e x).1
    let decode : (Fin n→ZMod 2) → (J→Fin b→ZMod 2) → (Fin n→ZMod 2) :=
      fun c z => e.symm (prefixPredict (e c) z)
    success id encode decode = ((2:ℝ)^b)/2^n := by
  classical
  dsimp only
  let e := binaryPrefixSplit n b hb
  have h := success_relabel (J := J) e
    (id : ((Fin b→ZMod 2) × (Fin (n-b)→ZMod 2)) → _)
    (fun (_ : J) x => x.1) prefixPredict
  -- The full center is retained: composing its decoder with e changes
  -- no information, and its two coordinates are exactly the original c.
  have h' : success (id : (Fin n→ZMod 2) → _) (fun (_ : J) x => (e x).1)
      (fun c z => e.symm (prefixPredict (e c) z)) =
    success (id ∘ e) (fun (_ : J) x => (e x).1)
      (fun c z => e.symm (prefixPredict c z)) := rfl
  rw [h',h,prefix_attainment j]
  have hc : Fintype.card (Fin (n-b)→ZMod 2)=2^(n-b) := by
    simp [Fintype.card_fun,ZMod.card]
  rw [hc,Nat.cast_pow,Nat.cast_ofNat]
  have hpow : (2:ℝ)^n = (2:ℝ)^b * (2:ℝ)^(n-b) := by
    rw [←pow_add,Nat.add_sub_of_le hb]
  rw [hpow]
  have hn : (2:ℝ)^b≠0 := by positivity
  field_simp [hn,show (2:ℝ)^(n-b) ≠ 0 by positivity]

end Nightfall.GSP.StarPrediction
