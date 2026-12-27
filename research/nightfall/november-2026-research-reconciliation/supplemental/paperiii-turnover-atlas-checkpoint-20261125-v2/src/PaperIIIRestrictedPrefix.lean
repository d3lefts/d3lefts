import ProductSphereCausalComposition

/-! Paper III, Lemma `lem:prefix`, original arbitrary-domain and arbitrary-stage
partition scope. The two comparison coordinates are exactly twice the
manuscript's averaged-row evaluations, which preserves their zeros and parity.
No topology zero theorem is needed for this lemma. -/
namespace Nightfall.PaperIIIRestrictedPrefix
open Nightfall.ProductSphereCausal Nightfall.GenuinePrefixPhase

abbrev Pair (n : ℕ) := Signal n × Signal n

def ReachableOn {n : ℕ} (a : CausalRows n) (D : Set (Signal n)) : Prop :=
  ∀ j, ContinuousOn a (transcript (amp a) j '' D)

theorem transcript_continuousOn {n : ℕ} (a : CausalRows n)
    (D : Set (Signal n)) (ha : ReachableOn a D) (j : ℕ) :
    ContinuousOn (transcript (amp a) j) D := by
  induction j with
  | zero => exact continuousOn_const
  | succ j ih =>
    have hr : ContinuousOn (fun x => a (transcript (amp a) j x)) D :=
      (ha j).comp ih (fun x hx => ⟨x, hx, rfl⟩)
    have hread := hr.clm_apply continuousOn_id
    have hc : ContinuousOn (fun x : Signal n =>
      ((a (transcript (amp a) j x)) x)^2 :: transcript (amp a) j x) D :=
      List.continuous_cons.continuousOn.comp ((hread.pow 2).prodMk ih)
        (fun _ _ => Set.mem_univ _)
    simpa only [transcript, amp] using hc

theorem comparison_continuousOn {n : ℕ} (a : CausalRows n)
    (D : Set (Signal n)) (ha : ReachableOn a D) (X : Set (Pair n))
    (hplus : Set.MapsTo (fun p : Pair n => p.1 + p.2) X D)
    (hminus : Set.MapsTo (fun p : Pair n => p.1 - p.2) X D)
    (j : ℕ) (w : Pair n → Signal n) (hw : ContinuousOn w X) :
    ContinuousOn (fun p : Pair n => comparison (amp a) j p.1 p.2 (w p)) X := by
  have ht := transcript_continuousOn a D ha j
  have hp := ht.comp (continuous_fst.add continuous_snd).continuousOn hplus
  have hm := ht.comp (continuous_fst.sub continuous_snd).continuousOn hminus
  have hrp : ContinuousOn (fun p : Pair n => a (transcript (amp a) j (p.1+p.2))) X :=
    (ha j).comp hp (fun p hx => ⟨p.1+p.2, hplus hx, rfl⟩)
  have hrm : ContinuousOn (fun p : Pair n => a (transcript (amp a) j (p.1-p.2))) X :=
    (ha j).comp hm (fun p hx => ⟨p.1-p.2, hminus hx, rfl⟩)
  exact (hrp.clm_apply hw).add (hrm.clm_apply hw)

/-- For any partition of the finite stages, a joint continuous pure-character
map on the actual pair domain has the stated parity, and every common zero
forces equality of the actual causal transcripts. A Boolean colour assigns
one and only one character to each stage. No off-domain regularity is used. -/
theorem genuine_prefix_symmetrization {n m : ℕ} (a : CausalRows n)
    (D : Set (Signal n)) (ha : ReachableOn a D) (X : Set (Pair n))
    (hplus : Set.MapsTo (fun p : Pair n => p.1 + p.2) X D)
    (hminus : Set.MapsTo (fun p : Pair n => p.1 - p.2) X D)
    (colour : Fin m → Bool) :
    ∃ g : Pair n → Fin m → ℝ,
      ContinuousOn g X ∧
      (∀ u v i, colour i = true → g (-u,v) i = -g (u,v) i ∧ g (u,-v) i = g (u,v) i) ∧
      (∀ u v i, colour i = false → g (-u,v) i = g (u,v) i ∧ g (u,-v) i = -g (u,v) i) ∧
      (∀ u v, (u,v) ∈ X → (∀ i, g (u,v) i = 0) →
        transcript (amp a) m (u+v) = transcript (amp a) m (u-v)) := by
  let g : Pair n → Fin m → ℝ := fun p i =>
    if colour i then comparison (amp a) i.val p.1 p.2 p.1
    else comparison (amp a) i.val p.1 p.2 p.2
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_pi.2
    intro i
    by_cases hi : colour i = true
    · simpa [g, hi] using comparison_continuousOn a D ha X hplus hminus i.val Prod.fst continuous_fst.continuousOn
    · simpa [g, hi] using comparison_continuousOn a D ha X hplus hminus i.val Prod.snd continuous_snd.continuousOn
  · intro u v i hi
    simp only [g, hi, if_true]
    constructor
    · rw [comparison_flip_left (amp a) (amp_neg a), comparison_neg_last]
    · exact comparison_flip_right (amp a) i.val u v u
  · intro u v i hi
    simp only [g, hi, Bool.false_eq_true, if_false]
    constructor
    · exact comparison_flip_left (amp a) (amp_neg a) i.val u v v
    · rw [comparison_flip_right, comparison_neg_last]
  · intro u v huv hz
    apply causal_collision_of_genuine_prefix_zeros (amp a) (amp_add a) (amp_sub a)
    intro j hj
    let i : Fin m := ⟨j,hj⟩
    have h := hz i
    by_cases hi : colour i = true
    · left
      simpa [g, hi, i] using h
    · right
      simpa [g, hi, i] using h

#print axioms genuine_prefix_symmetrization
end Nightfall.PaperIIIRestrictedPrefix
