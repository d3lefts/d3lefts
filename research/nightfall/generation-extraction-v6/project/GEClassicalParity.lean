import GETaskComparison

/-! Actual classical parity decoding, including arbitrary bit guesses,
uniform-average lower bound, and fixed-list exact attainment. -/
namespace Nightfall.GEv6.TaskComparison
open Finset
open Nightfall.PaperVIIAffinePosterior
open Nightfall.GEv6.ParityPath
section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod 2) V]
  [Finite (Secret (ZMod 2) V)]

abbrev ParitySpace (u : V) : Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) ({u} : Set V)

def parityGenerator (u : V) : ParitySpace u :=
  ⟨u,Submodule.subset_span (by simp)⟩

def parityEval (u : V) (s : Secret (ZMod 2) (ParitySpace u)) : ZMod 2 :=
  s (parityGenerator u)

theorem parity_eval_injective (u : V) : Function.Injective (parityEval u) := by
  intro a b he
  ext x
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp x.2
  have hx : x = c • parityGenerator u := by
    apply Subtype.ext
    exact hc.symm
  rw [hx,map_smul,map_smul]
  exact congrArg (fun z : ZMod 2 => c • z) he

theorem parity_space_rank (u : V) (hu : u ≠ 0) :
    Module.finrank (ZMod 2) (ParitySpace u) = 1 := by
  first
  | exact finrank_span_singleton hu
  | exact Submodule.finrank_span_singleton hu
  | exact?

theorem parity_intersection_zero (u : V) (S : Submodule (ZMod 2) V)
    (hu : u ∉ S) :
    (ParitySpace u ⊓ S : Submodule (ZMod 2) V) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx.1
  have h : c = 0 ∨ c = 1 := by
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with h | h
  · simpa [h] using hc.symm
  · exfalso
    apply hu
    have he : u=x := by simpa [h] using hc
    rw [he]
    exact hx.2

theorem parity_best_intersection_zero (R : Finset V) (q : ℕ) (u : V)
    (hu : ¬ WordBall R q u) : bestIntersectionRank (ParitySpace u) R q = 0 := by
  obtain ⟨J,hJ,hc,he⟩ := best_intersection_attained (ParitySpace u) R q
  have hn : u ∉ Submodule.span (ZMod 2) (J : Set V) := by
    intro h
    exact hu (read_span_in_word_ball R J q hJ hc u h)
  rw [← he]
  unfold intersectionRank
  rw [parity_intersection_zero u _ hn]
  simp

noncomputable def liftParityGuess (u : V) (b : ZMod 2) :
    Secret (ZMod 2) (ParitySpace u) := by
  classical
  exact if h : ∃ s : Secret (ZMod 2) (ParitySpace u), parityEval u s = b
    then Classical.choose h else 0

theorem lift_parity_correct (u : V) (b : ZMod 2)
    (s : Secret (ZMod 2) (ParitySpace u)) (hs : parityEval u s = b) :
    liftParityGuess u b = s := by
  classical
  unfold liftParityGuess
  rw [dif_pos (show ∃ z, parityEval u z = b from ⟨s,hs⟩)]
  apply parity_eval_injective u
  exact (Classical.choose_spec (show ∃ z, parityEval u z = b from ⟨s,hs⟩)).trans hs.symm

theorem parity_success_le_task_success (u : V) (t : Tree (ZMod 2) V)
    (g : List (V × ZMod 2) → ZMod 2) :
    actualRecovery (trace t) (fun s : Secret (ZMod 2) V => s u) g ≤
      actualRecovery (trace t) (ParitySpace u).dualRestrict
        (fun y => liftParityGuess u (g y)) := by
  classical
  let S := {s : Secret (ZMod 2) V // s u = g (trace t s)}
  let T := {s : Secret (ZMod 2) V //
    (ParitySpace u).dualRestrict s = liftParityGuess u (g (trace t s))}
  let f : S → T := fun s => ⟨s.1,by
    symm
    apply lift_parity_correct
    exact s.2⟩
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (congrArg (fun x : T => x.1) he)
  have hc : Nat.card S ≤ Nat.card T := Nat.card_le_card_of_injective f hf
  unfold actualRecovery
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem classical_parity_chance_upper (R : Finset V) (q : ℕ) (u : V) (hu : u ≠ 0)
    (hball : ¬ WordBall R q u) (t : Tree (ZMod 2) V) (ht : ReadSetBudget R q t)
    (g : List (V × ZMod 2) → ZMod 2)
    [Finite (Secret (ZMod 2) (ParitySpace u))] :
    actualRecovery (trace t) (fun s : Secret (ZMod 2) V => s u) g ≤ 1/2 := by
  have h := adaptive_recovery_bound (ParitySpace u) R q t ht
    (fun y => liftParityGuess u (g y))
  rw [parity_space_rank u hu,parity_best_intersection_zero R q u hball] at h
  norm_num at h
  exact (parity_success_le_task_success u t g).trans h

theorem fixed_word_trace_values (l : List V) (s : Secret (ZMod 2) V) :
    (trace (fixedReadTree l) s).map Prod.snd = l.map s := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fixedReadTree,trace,ih]

theorem fixed_word_sum_recovers (l : List V) (s : Secret (ZMod 2) V) :
    ((trace (fixedReadTree l) s).map Prod.snd).sum = s l.sum := by
  rw [fixed_word_trace_values]
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem word_exact_classical_recovery (R : Finset V) (q : ℕ) (u : V)
    (hu : WordBall R q u) :
    ∃ t : Tree (ZMod 2) V, ReadSetBudget R q t ∧
      ∃ g : List (V × ZMod 2) → ZMod 2, ∀ s : Secret (ZMod 2) V,
        g (trace t s) = s u := by
  obtain ⟨l,hl,hR,hs⟩ := hu
  refine ⟨fixedReadTree l,?_,fun y => (y.map Prod.snd).sum,?_⟩
  · intro s
    rw [fixed_read_trace_length]
    refine ⟨?_,hl⟩
    intro x hx
    unfold pathLabels at hx
    rw [fixed_read_trace_labels] at hx
    exact hR x (List.mem_toFinset.mp hx)
  · intro s
    change ((trace (fixedReadTree l) s).map Prod.snd).sum = s u
    rw [fixed_word_sum_recovers,hs]

theorem randomized_classical_parity_chance_upper
    {S : Type*} [Fintype S]
    (R : Finset V) (q : ℕ) (u : V) (hu : u ≠ 0)
    (hball : ¬ WordBall R q u)
    (t : S → Tree (ZMod 2) V) (ht : ∀ a, ReadSetBudget R q (t a))
    (g : S → List (V × ZMod 2) → ZMod 2)
    (p : S → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a=1)
    [Finite (Secret (ZMod 2) (ParitySpace u))] :
    (∑ a, p a * actualRecovery (trace (t a))
      (fun s : Secret (ZMod 2) V => s u) (g a)) ≤ 1/2 := by
  calc
    _ ≤ ∑ a, p a * (1/2) :=
      Finset.sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_left (classical_parity_chance_upper R q u hu hball
          (t a) (ht a) (g a)) (hp a))
    _ = _ := by rw [← Finset.sum_mul,hp1,one_mul]

theorem classical_parity_exact_cost (R : Finset V) (u : V) (h : ∃ q,WordBall R q u)
    (q : ℕ) (hq : parityLength R u h ≤ q) :
    ∃ t : Tree (ZMod 2) V, ReadSetBudget R q t ∧
      ∃ g : List (V × ZMod 2) → ZMod 2, ∀ s : Secret (ZMod 2) V,
        g (trace t s) = s u :=
  word_exact_classical_recovery R q u ((parity_length_iff R u h q).mpr hq)

theorem classical_parity_lower_cost (R : Finset V) (u : V) (hu : u ≠ 0)
    (h : ∃ q,WordBall R q u) (q : ℕ)
    (t : Tree (ZMod 2) V) (ht : ReadSetBudget R q t)
    (g : List (V × ZMod 2) → ZMod 2)
    [Finite (Secret (ZMod 2) (ParitySpace u))]
    (hs : 1/2 < actualRecovery (trace t) (fun s : Secret (ZMod 2) V => s u) g) :
    parityLength R u h ≤ q := by
  by_contra! hn
  have hb : ¬ WordBall R q u := fun he => (not_le_of_gt hn) ((parity_length_iff R u h q).mp he)
  exact (not_lt_of_ge (classical_parity_chance_upper R q u hu hb t ht g)) hs

end
end Nightfall.GEv6.TaskComparison
