import BlockSolution
import BlockRows
import Selector

/-!
# Local selector operators on the full independent sign cube

Function-level selectors `M_U`, local multiplication, degree tracking and the
block estimate of Lemma 5 for sums of local connected operators
(manuscript v2.1, §§4–6).
-/

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave6
open Nightfall.TensorCharacterV12.Selector
open Nightfall.TensorCharacterV12.ActualBlockSum
open Nightfall.TensorCharacterV21 (rowWeight rowWeight_apply rowWeight_zero rowWeight_norm)
set_option maxHeartbeats 20000000
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Flip of one coordinate (the Selector flip). -/
abbrev flip1 (x : I → Bool) (i : I) : I → Bool :=
  Nightfall.TensorCharacterV12.Selector.flip x i

/-- Flip all coordinates of `V`. -/
def flipSet (x : I → Bool) (V : Finset I) : I → Bool :=
  fun i => if i ∈ V then !x i else x i

theorem flipSet_empty (x : I → Bool) : flipSet x ∅ = x := by
  funext i
  simp [flipSet]

theorem flipSet_insert (x : I → Bool) (V : Finset I) (i : I) (hi : i ∉ V) :
    flipSet x (insert i V) = flipSet (flip1 x i) V := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [flipSet, flip1, Nightfall.TensorCharacterV12.Selector.flip, hi]
  · by_cases hv : j ∈ V
    · simp [flipSet, flip1, Nightfall.TensorCharacterV12.Selector.flip, hj, hv]
    · simp [flipSet, flip1, Nightfall.TensorCharacterV12.Selector.flip, hj, hv]

/-- The selector `M_U = ∏_{a ∈ U} (I - F_a)/2` acting on cube functions. -/
def sel (U : Finset I) (f : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  (∑ V ∈ U.powerset, (-1:ℝ)^V.card * f (flipSet x V)) / (2:ℝ)^U.card

theorem sel_empty (f : (I → Bool) → ℝ) (x : I → Bool) : sel ∅ f x = f x := by
  simp [sel, flipSet_empty]

theorem sel_insert (U : Finset I) (i : I) (hi : i ∉ U)
    (f : (I → Bool) → ℝ) (x : I → Bool) :
    sel (insert i U) f x = (sel U f x - sel U f (flip1 x i)) / 2 := by
  unfold sel
  rw [Finset.sum_powerset_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
  have he :
      (∑ V ∈ U.powerset, (-1:ℝ)^(insert i V).card * f (flipSet x (insert i V))) =
        -(∑ V ∈ U.powerset, (-1:ℝ)^V.card * f (flipSet (flip1 x i) V)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro V hV
    have hn : i ∉ V := fun h => hi ((Finset.mem_powerset.mp hV) h)
    rw [Finset.card_insert_of_notMem hn, pow_succ, flipSet_insert x V i hn]
    ring
  rw [he]
  ring

theorem sel_eval (U : Finset I) (p : Coeff I) (x : I → Bool) :
    sel U (fun y => ambientEval y p) x = ambientEval x (selector U p) := by
  induction U using Finset.induction_on generalizing x with
  | empty =>
    have he : selector ∅ p = p := by
      funext S
      simp [selector]
    rw [sel_empty, he]
  | @insert i U hi ih =>
    rw [sel_insert U i hi, selector_insert, selector_single_eval, ih x, ih (flip1 x i)]

theorem sel_bound (U : Finset I) (f : (I → Bool) → ℝ) (M : ℝ)
    (hf : ∀ x, |f x| ≤ M) (x : I → Bool) : |sel U f x| ≤ M := by
  induction U using Finset.induction_on generalizing x with
  | empty => rw [sel_empty]; exact hf x
  | @insert i U hi ih =>
    rw [sel_insert U i hi, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have ht := abs_sub_le (sel U f x) 0 (sel U f (flip1 x i))
    simp only [sub_zero, zero_sub, abs_neg] at ht
    have h1 := ih x
    have h2 := ih (flip1 x i)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith

theorem sel_const (U : Finset I) (hU : U.Nonempty) (r : ℝ) (x : I → Bool) :
    sel U (fun _ => r) x = 0 := by
  obtain ⟨i, hi⟩ := hU
  rw [← Finset.insert_erase hi, sel_insert _ _ (by simp)]
  have hc : sel (U.erase i) (fun _ => r) (flip1 x i) = sel (U.erase i) (fun _ => r) x := rfl
  rw [hc, sub_self, zero_div]

theorem sel_add (U : Finset I) (f g : (I → Bool) → ℝ) (x : I → Bool) :
    sel U (f + g) x = sel U f x + sel U g x := by
  unfold sel
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro V _
  simp only [Pi.add_apply]
  ring

theorem sel_smul (U : Finset I) (r : ℝ) (f : (I → Bool) → ℝ) (x : I → Bool) :
    sel U (r • f) x = r * sel U f x := by
  unfold sel
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro V _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem sel_sum {A : Type*} (U : Finset I) (T : Finset A)
    (F : A → (I → Bool) → ℝ) (x : I → Bool) :
    sel U (fun y => ∑ t ∈ T, F t y) x = ∑ t ∈ T, sel U (F t) x := by
  unfold sel
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- `g` depends only on the coordinates in `W`. -/
def Local (g : (I → Bool) → ℝ) (W : Finset I) : Prop :=
  ∀ x y : I → Bool, (∀ i ∈ W, x i = y i) → g x = g y

theorem flipSet_agree (x : I → Bool) (V W : Finset I) (h : Disjoint V W) :
    ∀ i ∈ W, flipSet x V i = x i := by
  intro i hi
  have hn : i ∉ V := fun hv => Finset.disjoint_left.mp h hv hi
  simp [flipSet, hn]

theorem sel_mul_local (U W : Finset I) (hd : Disjoint U W)
    (g F : (I → Bool) → ℝ) (hg : Local g W) (x : I → Bool) :
    sel U (fun y => g y * F y) x = g x * sel U F x := by
  unfold sel
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro V hV
  have hVU := Finset.mem_powerset.mp hV
  have hgx : g (flipSet x V) = g x :=
    hg _ _ (flipSet_agree x V W (hd.mono_left hVU))
  dsimp only
  rw [hgx]
  ring

theorem sel_sel (U V : Finset I) (hd : Disjoint U V)
    (f : (I → Bool) → ℝ) (x : I → Bool) :
    sel U (fun y => sel V f y) x = sel (U ∪ V) f x := by
  induction U using Finset.induction_on generalizing x with
  | empty =>
    rw [sel_empty, Finset.empty_union]
  | @insert i U hi ih =>
    have hdU : Disjoint U V := hd.mono_left (Finset.subset_insert i U)
    have hiV : i ∉ V := fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self i U) h
    have hiUV : i ∉ U ∪ V := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hi h
      · exact hiV h
    rw [sel_insert U i hi, ih hdU x, ih hdU (flip1 x i), Finset.insert_union,
      sel_insert (U ∪ V) i hiUV]

/-! ## Polynomials of bounded degree on the full cube -/

/-- A cube function is a polynomial of degree at most `h`. -/
def IsPoly (f : (I → Bool) → ℝ) (h : ℕ) : Prop :=
  ∃ c : Coeff I, Degree c h ∧ ∀ x, f x = ambientEval x c

theorem degree_add (c d : Coeff I) (h : ℕ) (hc : Degree c h) (hd : Degree d h) :
    Degree (c + d) h := by
  intro S hS
  simp [hc S hS, hd S hS]

theorem degree_smul (r : ℝ) (c : Coeff I) (h : ℕ) (hc : Degree c h) :
    Degree (r • c) h := by
  intro S hS
  simp [hc S hS]

theorem degree_sum {A : Type*} (T : Finset A) (c : A → Coeff I) (h : ℕ)
    (hc : ∀ t ∈ T, Degree (c t) h) : Degree (∑ t ∈ T, c t) h := by
  intro S hS
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun t ht => hc t ht S hS)

theorem degree_deletion (U C : Finset I) (c : Coeff I) (h : ℕ) (hc : Degree c h) :
    Degree (deletion U C c) h := by
  intro T hT
  show (∑ W : Finset I, if U ⊆ W ∧ W \ C = T then c W else 0) = 0
  apply Finset.sum_eq_zero
  intro W _
  split_ifs with hw
  · apply hc
    have hle : T.card ≤ W.card := by
      rw [← hw.2]
      exact Finset.card_le_card Finset.sdiff_subset
    omega
  · rfl

theorem monomial_sq (x : I → Bool) (S : Finset I) :
    monomial x S * monomial x S = 1 := by
  have h := monomial_abs x S
  have h2 : (monomial x S)^2 = 1 := by
    rw [← sq_abs, h, one_pow]
  simpa [sq] using h2

theorem monomial_mul_selector (x : I → Bool) (U V : Finset I) (hV : V ⊆ U)
    (c : Coeff I) :
    monomial x V * ambientEval x (selector U c) = ambientEval x (deletion U V c) := by
  rw [← deletion_selector_identity x U V hV c]
  calc
    monomial x V * (ambientEval x (deletion U V c) * monomial x V) =
        ambientEval x (deletion U V c) * (monomial x V * monomial x V) := by ring
    _ = _ := by rw [monomial_sq, mul_one]

/-- Walsh expansion of a function depending only on the coordinates `W`. -/
theorem local_expansion (W : Finset I) (g : (I → Bool) → ℝ) (hg : Local g W) :
    ∃ lam : Finset I → ℝ, ∀ x, g x = ∑ V ∈ W.powerset, lam V * monomial x V := by
  induction W using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨fun _ => g (fun _ => true), ?_⟩
    intro x
    have hx : g x = g (fun _ => true) := hg _ _ (fun i hi => by simp at hi)
    simp [hx, monomial]
  | @insert a W ha ih =>
    let gT : (I → Bool) → ℝ := fun y => g (Function.update y a true)
    let gF : (I → Bool) → ℝ := fun y => g (Function.update y a false)
    have hloc (b : Bool) : Local (fun y => g (Function.update y a b)) W := by
      intro x y hxy
      apply hg
      intro i hi
      by_cases hia : i = a
      · subst hia
        simp
      · have hiW : i ∈ W := by
          rcases Finset.mem_insert.mp hi with h | h
          · exact False.elim (hia h)
          · exact h
        rw [Function.update_of_ne hia, Function.update_of_ne hia]
        exact hxy i hiW
    obtain ⟨lT, hT⟩ := ih gT (hloc true)
    obtain ⟨lF, hF⟩ := ih gF (hloc false)
    refine ⟨fun V => if a ∈ V then (lT (V.erase a) - lF (V.erase a)) / 2
      else (lT V + lF V) / 2, ?_⟩
    intro x
    rw [Finset.sum_powerset_insert ha]
    have h1 : (∑ V ∈ W.powerset, (if a ∈ V then (lT (V.erase a) - lF (V.erase a)) / 2
        else (lT V + lF V) / 2) * monomial x V) = (gT x + gF x) / 2 := by
      rw [hT x, hF x, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro V hV
      have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
      rw [if_neg haV]
      ring
    have h2 : (∑ V ∈ W.powerset, (if a ∈ insert a V then
        (lT ((insert a V).erase a) - lF ((insert a V).erase a)) / 2
        else (lT (insert a V) + lF (insert a V)) / 2) * monomial x (insert a V)) =
        sign (x a) * ((gT x - gF x) / 2) := by
      rw [hT x, hF x, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro V hV
      have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
      rw [if_pos (Finset.mem_insert_self a V), Finset.erase_insert haV]
      have hm : monomial x (insert a V) = sign (x a) * monomial x V := by
        unfold monomial
        rw [Finset.prod_insert haV]
      rw [hm]
      ring
    rw [h1, h2]
    cases hxa : x a
    · have hg' : g x = gF x := by
        show g x = g (Function.update x a false)
        rw [← hxa, Function.update_eq_self]
      have hs : sign false = (-1:ℝ) := by simp [sign]
      rw [hg', hs]
      ring
    · have hg' : g x = gT x := by
        show g x = g (Function.update x a true)
        rw [← hxa, Function.update_eq_self]
      have hs : sign true = (1:ℝ) := by simp [sign]
      rw [hg', hs]
      ring

/-- Multiplying a selected polynomial by a function local to the selected set
does not increase degree (manuscript §5.3). -/
theorem isPoly_local_selector (U : Finset I) (g : (I → Bool) → ℝ) (hg : Local g U)
    (f : (I → Bool) → ℝ) (h : ℕ) (hf : IsPoly f h) :
    IsPoly (fun x => g x * sel U f x) h := by
  obtain ⟨c, hc, hfc⟩ := hf
  obtain ⟨lam, hlam⟩ := local_expansion U g hg
  refine ⟨∑ V ∈ U.powerset, lam V • deletion U V c, ?_, ?_⟩
  · apply degree_sum
    intro V _
    exact degree_smul _ _ h (degree_deletion U V c h hc)
  · intro x
    have hfe : f = fun y => ambientEval y c := funext hfc
    rw [hfe]
    dsimp only
    rw [sel_eval, hlam x, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro V hV
    rw [map_smul, smul_eq_mul, mul_assoc,
      monomial_mul_selector x U V (Finset.mem_powerset.mp hV) c]

theorem isPoly_sum {A : Type*} (T : Finset A) (F : A → (I → Bool) → ℝ) (h : ℕ)
    (hF : ∀ t ∈ T, IsPoly (F t) h) : IsPoly (fun x => ∑ t ∈ T, F t x) h := by
  classical
  choose c hc hcx using hF
  refine ⟨∑ t ∈ T.attach, c t.1 t.2, ?_, ?_⟩
  · apply degree_sum
    intro t _
    exact hc t.1 t.2
  · intro x
    dsimp only
    rw [map_sum, ← Finset.sum_attach T (fun t => F t x)]
    apply Finset.sum_congr rfl
    intro t _
    exact hcx t.1 t.2 x

/-! ## Cluster operators -/

/-- `∑_{U ∈ T} ℓ(U) M_U` as a linear map on cube functions. -/
def clusterLin (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ) :
    ((I → Bool) → ℝ) →ₗ[ℝ] ((I → Bool) → ℝ) where
  toFun f x := ∑ U ∈ T, ell U x * sel U f x
  map_add' f g := by
    funext x
    show (∑ U ∈ T, ell U x * sel U (f + g) x) =
      (∑ U ∈ T, ell U x * sel U f x) + (∑ U ∈ T, ell U x * sel U g x)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U _
    rw [sel_add]
    ring
  map_smul' r f := by
    funext x
    show (∑ U ∈ T, ell U x * sel U (r • f) x) = r * (∑ U ∈ T, ell U x * sel U f x)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    rw [sel_smul]
    ring

theorem clusterLin_apply (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (f : (I → Bool) → ℝ) (x : I → Bool) :
    clusterLin T ell f x = ∑ U ∈ T, ell U x * sel U f x := rfl

theorem clusterLin_isPoly (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (hell : ∀ U ∈ T, Local (ell U) U) (f : (I → Bool) → ℝ) (h : ℕ) (hf : IsPoly f h) :
    IsPoly (clusterLin T ell f) h := by
  have he : clusterLin T ell f = fun x => ∑ U ∈ T, ell U x * sel U f x := rfl
  rw [he]
  exact isPoly_sum T (fun U x => ell U x * sel U f x) h
    (fun U hU => isPoly_local_selector U (ell U) (hell U hU) f h hf)

theorem clusterLin_const (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (hT : ∀ U ∈ T, U.Nonempty) : clusterLin T ell (fun _ => 1) = 0 := by
  funext x
  rw [clusterLin_apply]
  apply Finset.sum_eq_zero
  intro U hU
  rw [sel_const U (hT U hU), mul_zero]

theorem clusterLin_norm (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hell : ∀ U ∈ T, ∀ x, |ell U x| ≤ C)
    (f : (I → Bool) → ℝ) (hf : ∀ y, |f y| ≤ 1) (x : I → Bool) :
    |clusterLin T ell f x| ≤ C * T.card := by
  rw [clusterLin_apply]
  calc
    _ ≤ ∑ U ∈ T, |ell U x * sel U f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ T, C := by
      apply Finset.sum_le_sum
      intro U hU
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hell U hU x) (sel_bound U f 1 hf x)
        (abs_nonneg _) hC
    _ = C * T.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Replace the coordinates of one block by those of `y`. -/
def replaceBlk {B : Type*} [DecidableEq B] (block : I → B) (b : B)
    (x y : I → Bool) : I → Bool := fun i => if block i = b then y i else x i

theorem clusterLin_local {B : Type*} [DecidableEq B] (block : I → B) (b : B)
    (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (hlocal : ∀ U ∈ T, ∀ i ∈ U, block i = b)
    (f : (I → Bool) → ℝ) (x : I → Bool) :
    clusterLin T ell (fun y => f (replaceBlk block b x y)) x = clusterLin T ell f x := by
  rw [clusterLin_apply, clusterLin_apply]
  apply Finset.sum_congr rfl
  intro U hU
  congr 1
  unfold sel
  congr 1
  apply Finset.sum_congr rfl
  intro V hV
  have he : replaceBlk block b x (flipSet x V) = flipSet x V := by
    funext i
    by_cases hi : block i = b
    · simp [replaceBlk, hi]
    · have hn : i ∉ V := fun h => hi (hlocal U hU i ((Finset.mem_powerset.mp hV) h))
      simp [replaceBlk, hi, flipSet, hn]
  dsimp only
  rw [he]

/-- Lemma 5 applied to the block sums of one partition (exact finite form). -/
theorem cluster_partition_bound {B : Type*} [Fintype B] [DecidableEq B]
    (block : I → B) (tag : Finset I → B) (T : Finset (Finset I))
    (ell : Finset I → (I → Bool) → ℝ) (h N : ℕ) (C M : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (p : Coeff I) (hp : Degree p h) (hb : Bounded p M)
    (hT : ∀ U ∈ T, U.Nonempty) (hell : ∀ U ∈ T, ∀ x, |ell U x| ≤ C)
    (hlocal : ∀ U ∈ T, ∀ i ∈ U, block i = tag U)
    (hcount : ∀ b, (T.filter (fun U => tag U = b)).card ≤ N) (x : I → Bool) :
    |clusterLin T ell (fun y => ambientEval y p) x| ≤ 2 * (h:ℝ)^2 * (C * N) * M := by
  classical
  let A : B → ((I → Bool) → ℝ) →ₗ[ℝ] ((I → Bool) → ℝ) :=
    fun b => clusterLin (T.filter (fun U => tag U = b)) ell
  let v : B → (I → Bool) → ℝ := fun b y => rowWeight (A b) x y
  have hz (b : B) : ∑ y, v b y = 0 := by
    apply rowWeight_zero
    exact clusterLin_const _ _ (fun U hU => hT U (Finset.mem_filter.mp hU).1)
  have hn (b : B) : ∑ y, |v b y| ≤ C * N := by
    apply rowWeight_norm
    intro f hf y
    have h1 := clusterLin_norm (T.filter (fun U => tag U = b)) ell C hC
      (fun U hU => hell U (Finset.mem_filter.mp hU).1) f hf y
    exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount b) hC)
  have hrep (b : B) :
      A b (fun y => ambientEval y p) x =
        ∑ y, v b y * ambientEval (fun i => if block i = b then y i else x i) p := by
    have he := clusterLin_local block b (T.filter (fun U => tag U = b)) ell
      (fun U hU i hi => (hlocal U (Finset.mem_filter.mp hU).1 i hi).trans
        (Finset.mem_filter.mp hU).2) (fun y => ambientEval y p) x
    rw [← he, rowWeight_apply]
    rfl
  have hsum : clusterLin T ell (fun y => ambientEval y p) x =
      ∑ b, A b (fun y => ambientEval y p) x := by
    rw [clusterLin_apply]
    simp only [A, clusterLin_apply]
    exact (Finset.sum_fiberwise T tag _).symm
  rw [hsum]
  simp_rw [hrep]
  have hNC : 0 ≤ C * N := mul_nonneg hC (Nat.cast_nonneg N)
  have := actual_cube_block_bound block p h hp x v (C * N) M hNC hM hb hz hn
  linarith [this, show 2 * (h:ℝ)^2 * (C * N) * M = 2 * (h:ℝ)^2 * (C * N) * M from rfl]

/-- Equation (8) in cover form: every operator support is assigned to one of
the partitions in `cover`, and lies in a single block of that partition. -/
theorem cluster_cover_bound {B J : Type*} [Fintype B] [DecidableEq B] [DecidableEq J]
    (cover : Finset J) (block : J → I → B) (assign : Finset I → J) (tag : Finset I → B)
    (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (h u n : ℕ) (C M : ℝ) (hu : 0 < u) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hsize : ∀ U ∈ T, U.card = u)
    (hell : ∀ U ∈ T, ∀ x, |ell U x| ≤ C)
    (hassign : ∀ U ∈ T, assign U ∈ cover)
    (hlocal : ∀ U ∈ T, ∀ i ∈ U, block (assign U) i = tag U)
    (hblock : ∀ j ∈ cover, ∀ b, ((univ : Finset I).filter (fun i => block j i = b)).card ≤ n)
    (f : (I → Bool) → ℝ) (hf : IsPoly f h) (hb : ∀ x, |f x| ≤ M) (x : I → Bool) :
    |clusterLin T ell f x| ≤ 2 * (h:ℝ)^2 * C * (n.choose u : ℝ) * cover.card * M := by
  classical
  obtain ⟨p, hp, hfp⟩ := hf
  have hfe : f = fun y => ambientEval y p := funext hfp
  have hbp : Bounded p M := fun y => by rw [← hfp y]; exact hb y
  subst hfe
  let Tj : J → Finset (Finset I) := fun j => T.filter (fun U => assign U = j)
  have hcount (j : J) (hj : j ∈ cover) (b : B) :
      ((Tj j).filter (fun U => tag U = b)).card ≤ n.choose u := by
    let S := (univ : Finset I).filter (fun i => block j i = b)
    have hsub : (Tj j).filter (fun U => tag U = b) ⊆ S.powersetCard u := by
      intro U hU
      obtain ⟨hU', ht⟩ := Finset.mem_filter.mp hU
      obtain ⟨hUT, ha⟩ := Finset.mem_filter.mp hU'
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, hsize U hUT⟩
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have := hlocal U hUT i hi
      rw [ha, ht] at this
      exact this
    calc
      _ ≤ (S.powersetCard u).card := Finset.card_le_card hsub
      _ = S.card.choose u := Finset.card_powersetCard u S
      _ ≤ n.choose u := Nat.choose_le_choose u (hblock j hj b)
  have hterm (j : J) (hj : j ∈ cover) :
      |clusterLin (Tj j) ell (fun y => ambientEval y p) x| ≤
        2 * (h:ℝ)^2 * (C * (n.choose u : ℕ)) * M := by
    apply cluster_partition_bound (block j) tag (Tj j) ell h (n.choose u) C M hC hM p hp hbp
    · intro U hU
      apply Finset.card_pos.mp
      rw [hsize U (Finset.mem_filter.mp hU).1]
      exact hu
    · exact fun U hU => hell U (Finset.mem_filter.mp hU).1
    · intro U hU i hi
      obtain ⟨hUT, ha⟩ := Finset.mem_filter.mp hU
      have := hlocal U hUT i hi
      rw [ha] at this
      exact this
    · exact hcount j hj
  have hsum : clusterLin T ell (fun y => ambientEval y p) x =
      ∑ j ∈ cover, clusterLin (Tj j) ell (fun y => ambientEval y p) x := by
    simp only [clusterLin_apply, Tj]
    exact (Finset.sum_fiberwise_of_maps_to hassign _).symm
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ cover, |clusterLin (Tj j) ell (fun y => ambientEval y p) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ cover, 2 * (h:ℝ)^2 * (C * (n.choose u : ℕ)) * M :=
      Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

end
end Nightfall.TC21
