import GEActualTaskRecovery
import GEParityReadSpan
import GEQuantumRecovery

/-! Equal-budget task comparison, using the actual circuit frequency
ball. An intersection of an original-read span with the task space
injects into the zero-nuisance quantum slice. All padding is explicit. -/
namespace Nightfall.GEv6.TaskComparison
open Finset
open Nightfall.PaperVIIAffinePosterior
open Nightfall.GEv6.ParityPath
open Nightfall.GEv6

section Padded
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

theorem list_to_padded_frequency (R : Finset V) :
    ∀ (l : List V) (n : ℕ), l.length = n →
      (∀ x ∈ l, x ∈ R) →
      ∃ b : Fin n → ↥R, (∑ i, (b i : V)) = l.sum := by
  intro l
  induction l with
  | nil =>
    intro n hn hr
    have hn' : n = 0 := by simpa using hn.symm
    subst n
    exact ⟨Fin.elim0,by simp⟩
  | cons a l ih =>
    intro n hn hr
    cases n with
    | zero => simp at hn
    | succ n =>
      have hn' : l.length = n := by simpa using hn
      obtain ⟨b,hb⟩ := ih n hn' (fun x hx => hr x (List.mem_cons.mpr (Or.inr hx)))
      refine ⟨Fin.cons ⟨a,hr a (by simp)⟩ b,?_⟩
      rw [Fin.sum_univ_succ,List.sum_cons]
      simp [hb]

theorem word_ball_padded_frequency (R : Finset V) (h0 : 0 ∈ R)
    (q : ℕ) (u : V) (hu : WordBall R q u) :
    ∃ b : Fin q → ↥R, (∑ i, (b i : V)) = u := by
  obtain ⟨l,hl,hr,hs⟩ := (word_ball_exact_padding R h0 q u).mp hu
  obtain ⟨b,hb⟩ := list_to_padded_frequency R l q hl hr
  exact ⟨b,hb.trans hs⟩

end Padded
section Comparison
variable {V U : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod 2) V]
  [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] [DecidableEq U]

theorem best_intersection_le_task_dimension (W : Submodule (ZMod 2) V)
    (R : Finset V) (q : ℕ) :
    bestIntersectionRank W R q ≤ Module.finrank (ZMod 2) W := by
  unfold bestIntersectionRank
  apply Finset.sup_le
  intro J _
  exact Submodule.finrank_mono inf_le_left

theorem actual_query_ball_of_word (W : Submodule (ZMod 2) V)
    [Fintype W] [DecidableEq W]
    (e : V ≃ₗ[ZMod 2] (W × U)) (R : Finset V) (h0 : 0 ∈ R)
    (q : ℕ) (v : V) (hv : WordBall R q v) :
    e v ∈ queryBall (fun a : ↥R => e (a : V)) q := by
  obtain ⟨b,hb⟩ := word_ball_padded_frequency R h0 q v hv
  apply Finset.mem_image.mpr
  refine ⟨b,Finset.mem_univ _,?_⟩
  unfold pathFrequency
  rw [← map_sum,hb]

theorem task_intersection_in_actual_slice
    (W : Submodule (ZMod 2) V) [Fintype W] [DecidableEq W]
    (e : V ≃ₗ[ZMod 2] (W × U)) (hW : ∀ w : W, (e (w : V)).2 = 0)
    (R J : Finset V) (h0 : 0 ∈ R) (q : ℕ) (hJ : J ⊆ R) (hc : J.card ≤ q) :
    2 ^ intersectionRank W J ≤
      (taskSlice (queryBall (fun a : ↥R => e (a : V)) q) (0 : U)).card := by
  classical
  let S : Submodule (ZMod 2) V := W ⊓ Submodule.span (ZMod 2) (J : Set V)
  letI : Fintype S := Fintype.ofFinite _
  let f : S → W := fun x => (e (x : V)).1
  have hz (x : S) : (e (x : V)).2 = 0 := hW ⟨x.1,x.2.1⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply e.injective
    exact Prod.ext he ((hz x).trans (hz y).symm)
  have hsub : Finset.univ.image f ⊆
      taskSlice (queryBall (fun a : ↥R => e (a : V)) q) (0 : U) := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
    have hx : (x : V) ∈ Submodule.span (ZMod 2) (J : Set V) := x.2.2
    have hb := read_span_in_word_ball R J q hJ hc (x : V) hx
    have hm := actual_query_ball_of_word W e R h0 q (x : V) hb
    have he : e (x : V) = (f x,0) := Prod.ext rfl (hz x)
    rw [he] at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ] at hle
  have hcard : Fintype.card S = 2 ^ intersectionRank W J := by
    rw [← Nat.card_eq_fintype_card,finite_space_cardinality (ZMod 2)]
    simp [intersectionRank,S]
  rw [hcard] at hle
  exact hle

noncomputable def actualMaxSlice (W : Submodule (ZMod 2) V)
    [Fintype W] [DecidableEq W] (e : V ≃ₗ[ZMod 2] (W × U))
    (R : Finset V) (q : ℕ) : ℕ :=
  Finset.univ.sup (fun u : U =>
    (taskSlice (queryBall (fun a : ↥R => e (a : V)) q) u).card)

theorem classical_rank_le_actual_quantum_slice
    (W : Submodule (ZMod 2) V) [Fintype W] [DecidableEq W]
    (e : V ≃ₗ[ZMod 2] (W × U)) (hW : ∀ w : W, (e (w : V)).2 = 0)
    (R : Finset V) (h0 : 0 ∈ R) (q : ℕ) :
    2 ^ bestIntersectionRank W R q ≤ actualMaxSlice W e R q := by
  obtain ⟨J,hJ,hc,he⟩ := best_intersection_attained W R q
  rw [← he]
  apply (task_intersection_in_actual_slice W e hW R J h0 q hJ hc).trans
  unfold actualMaxSlice
  exact Finset.le_sup (f := fun u : U =>
    (taskSlice (queryBall (fun a : ↥R => e (a : V)) q) u).card)
    (Finset.mem_univ (0 : U))

theorem classical_recovery_le_slice_ratio
    (W : Submodule (ZMod 2) V) [Fintype W] [DecidableEq W]
    (e : V ≃ₗ[ZMod 2] (W × U)) (hW : ∀ w : W, (e (w : V)).2 = 0)
    (R : Finset V) (h0 : 0 ∈ R) (q : ℕ) :
    1 / (2 : ℝ) ^ (Module.finrank (ZMod 2) W - bestIntersectionRank W R q) ≤
      (actualMaxSlice W e R q : ℝ) / Fintype.card W := by
  have hdim := best_intersection_le_task_dimension W R q
  have hcard : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [← Nat.card_eq_fintype_card,finite_space_cardinality (ZMod 2)]
    simp
  have hle : (2 : ℝ)^bestIntersectionRank W R q ≤ (actualMaxSlice W e R q : ℝ) := by
    exact_mod_cast classical_rank_le_actual_quantum_slice W e hW R h0 q
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat]
  have hpow : (2 : ℝ)^Module.finrank (ZMod 2) W =
      2^bestIntersectionRank W R q *
        2^(Module.finrank (ZMod 2) W - bestIntersectionRank W R q) := by
    rw [← pow_add,Nat.add_sub_of_le hdim]
  rw [hpow]
  have ha : 0 < (2 : ℝ)^bestIntersectionRank W R q := by positivity
  have hb : 0 < (2 : ℝ)^(Module.finrank (ZMod 2) W - bestIntersectionRank W R q) := by positivity
  apply (le_div_iff₀ (mul_pos ha hb)).2
  calc
    _ = (2 : ℝ)^bestIntersectionRank W R q := by field_simp [hb.ne']
    _ ≤ _ := hle

theorem random_classical_recovery_le_slice_ratio
    {S : Type*} [Fintype S] (W : Submodule (ZMod 2) V)
    [Fintype W] [DecidableEq W] [Finite (Secret (ZMod 2) V)] [Finite (Secret (ZMod 2) W)]
    (e : V ≃ₗ[ZMod 2] (W × U)) (hW : ∀ w : W, (e (w : V)).2 = 0)
    (R : Finset V) (h0 : 0 ∈ R) (q : ℕ)
    (T : S → Tree (ZMod 2) V) (hT : ∀ s, ReadSetBudget R q (T s))
    (g : S → List (V × ZMod 2) → Secret (ZMod 2) W)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) :
    (∑ s, p s * actualRecovery (trace (T s)) W.dualRestrict (g s)) ≤
      (actualMaxSlice W e R q : ℝ) / Fintype.card W := by
  calc
    _ ≤ ∑ s, p s * (1 / (2 : ℝ) ^
        (Module.finrank (ZMod 2) W - bestIntersectionRank W R q)) :=
      Finset.sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_left (adaptive_recovery_bound W R q (T s) (hT s) (g s)) (hp s))
    _ = _ := by rw [← Finset.sum_mul,hp1,one_mul]
    _ ≤ _ := classical_recovery_le_slice_ratio W e hW R h0 q

end Comparison
end Nightfall.GEv6.TaskComparison
