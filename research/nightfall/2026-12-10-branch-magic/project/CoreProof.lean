import CoreStatements

namespace BranchMagic

private theorem transcript_split {X : Type} (read : ReadPolicy X) (y : ℝ)
    (x : X) (hx : read 0 [] x = y) (n : ℕ) :
    transcript read (n + 1) x = transcript (tailPolicy read y) n x ++ [y] := by
  induction n with
  | zero => simp [transcript, hx]
  | succ n ih =>
    change read (n + 1) (transcript read (n + 1) x) x ::
      transcript read (n + 1) x =
      (tailPolicy read y n (transcript (tailPolicy read y) n x) x ::
        transcript (tailPolicy read y) n x) ++ [y]
    rw [ih]
    rfl

theorem fibre_restriction : fibreRestriction := by
  intro X read n y hex x z h
  apply Subtype.ext
  apply hex
  change transcript (tailPolicy read y) n x.val = transcript (tailPolicy read y) n z.val at h
  rw [transcript_split read y x.val x.property n,
    transcript_split read y z.val z.property n]
  exact congrArg (fun l : List ℝ => l ++ [y]) h

theorem lemma33_counterexample : lemma33Counterexample := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all [transcript, directRead]
  · intro read h
    have hfalse : (false : Bool) = true := h rfl
    cases hfalse
  · intro x y h
    cases x <;> cases y <;> simp_all [transcript, paddedRead]
  · intro x
    simp [paddedRead]

private theorem menu_transcript_eq {X : Type} {p : ℕ} (menu : Fin p → X → ℝ)
    (choose : ℕ → List ℝ → Fin p) {x y : X}
    (h : ∀ i, menu i x = menu i y) (n : ℕ) :
    transcript (fun t h z => menu (choose t h) z) n x =
      transcript (fun t h z => menu (choose t h) z) n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [transcript, ih, h]

theorem repertoire_bound : repertoireBound := by
  intro X inst p n menu choose hc he
  refine ⟨fun x i => menu i x, continuous_pi hc, ?_⟩
  intro x y h
  apply he
  exact menu_transcript_eq menu choose (fun i => congrFun h i) n

private theorem bit_difference (x g v : ZMod 2) :
    bitInt x - bitInt (x + g) - bitInt (x + v) + bitInt (x + g + v) =
      bitInt g * bitInt v * (4 * bitInt x - 2) := by
  revert x g v
  decide

theorem parity_difference : parityDifference := by
  intro V inst y x g v
  simpa only [map_add] using bit_difference (y x) (y g) (y v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_cubic_witness : seedCubicWitness := by
  unfold seedCubicWitness
  decide

end BranchMagic
