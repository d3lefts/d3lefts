import VolumeII.NoticeUniform
import VolumeII.Calendar

/-! The same delays work for every admissible moving outage. The predictor
below initializes once and uses only its current trits and the public phase. -/

namespace VolumeII.Network
open Plant

theorem execute_planPhases (h : History) :
    (execute h).map Prod.fst = planPhases (h.map Prod.fst).flatten := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    simp only [execute, planPhases, List.flatMap_cons, List.map_append,
      List.map_cons, List.flatten_cons, List.map_map] at ih ⊢
    have append_phases (w v : Cuts.Plan) :
        planPhases (w ++ v) = planPhases w ++ planPhases v := by
      induction w with
      | nil => rfl
      | cons a w rest => exact congrArg (List.cons (a.1 : T)) rest
    exact (congrArg (fun rest : List T => planPhases p.1 ++ rest) ih).trans
      (append_phases p.1 (h.map Prod.fst).flatten).symm

/-- The candidate plan, the pre-call delays and the trailing delay are
all fixed before the choice of any outage history. -/
theorem uniform_motion_iff (z : ℕ) (w : Cuts.Plan) :
    (∃ (ds : List ℕ) (d : ℕ), ∀ h : History, allowed z w h →
      TimedRecovery ds d (execute h)) ↔
    (∀ h : History, allowed z w h → CanRecover (execute h)) := by
  constructor
  · rintro ⟨ds, d, ok⟩ h hh
    exact timed_possible (ok h hh)
  · intro ok
    refine ⟨waitPattern 0 (planPhases w), 78, ?_⟩
    intro h hh
    have witness := timed_canonical (execute h) (ok h hh)
    rw [execute_planPhases, hh.1] at witness
    exact witness

theorem uniform_motion (z : ℕ) (hz : z ≤ 5) :
    IsLeast {n : ℕ | ∃ w : Cuts.Plan, w.length = n ∧
      ∃ (ds : List ℕ) (d : ℕ), ∀ h : History, allowed z w h →
        TimedRecovery ds d (execute h)} (Cuts.price z) := by
  obtain ⟨⟨w, hw, ok⟩, lower⟩ := motion_with_free_waits z hz
  constructor
  · exact ⟨w, hw, (uniform_motion_iff z w).mpr ok⟩
  · rintro n ⟨v, hv, h⟩
    exact lower ⟨v, hv, (uniform_motion_iff z v).mp h⟩

end VolumeII.Network

namespace VolumeII.Plant

/-- Only passive steps advance the public clock. The initial state of the
plant is unavailable to the three operations on the persistent trits. -/
def onlineRead {I : Type} {n : ℕ}
    (out : T → (Fin n → T) → T)
    (passive : T → (Fin n → T) → (Fin n → T))
    (command : T → I → (Fin n → T) → (Fin n → T))
    (t : T) (x : Fin n → T) : List (Option I) → T
  | [] => out t x
  | none :: w => onlineRead out passive command (t+1) (passive t x) w
  | some i :: w => onlineRead out passive command t (command t i x) w

def Online {I : Type} (m : Menu I) (n : ℕ) : Prop :=
  ∃ (init : State → (Fin n → T))
    (out : T → (Fin n → T) → T)
    (passive : T → (Fin n → T) → (Fin n → T))
    (command : T → I → (Fin n → T) → (Fin n → T)),
    ∀ (z : State) (w : List (Option I)),
      onlineRead out passive command 0 (init z) w = observe m 0 z w

/-- One fixed trit alphabet suffices at every public phase. Factoring the
operations through the present encoding makes the update independent of
the choice of a representative, even after repeated commands. -/
theorem online_iff_fits (I : Type) (m : Menu I) (P : Profile)
    (hp : Realizes m P) (n : ℕ) : Online m n ↔ Fits m n := by
  classical
  constructor
  · rintro ⟨init, out, passive, command, good⟩
    refine ⟨init, ?_⟩
    intro z y e w
    rw [← good z w, ← good y w, e]
  · intro good
    have size := (capacity hp n).mp good
    have count : Fintype.card (Fin n → T) = 3^n := by simp [T, ZMod.card]
    have embed (t : T) : ∃ f : Mem t P → (Fin n → T), Function.Injective f := by
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Mem t P) ≤ Fintype.card (Fin n → T) by
          rw [memory_count, count]
          exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mpr size)
      exact ⟨f, f.injective⟩
    choose f inj using embed
    let enc (t : T) (z : State) : Fin n → T := f t (code t P z)
    have ker (t : T) (z y : State) : enc t z = enc t y ↔ Same m t z y :=
      ⟨fun e => (kernel hp t z y).mp (inj t e),
       fun h => congrArg (f t) ((kernel hp t z y).mpr h)⟩
    have reader (t : T) : ∃ d : (Fin n → T) → T, ∀ z : State, d (enc t z) = z.c := by
      apply (decoder_iff (enc t) State.c).mpr
      exact fun z y e => ((ker t z y).mp e).center
    have timer (t : T) : ∃ d : (Fin n → T) → (Fin n → T),
        ∀ z : State, d (enc t z) = enc (t+1) (tick z) := by
      apply (decoder_iff (enc t) (fun z => enc (t+1) (tick z))).mpr
      exact fun z y e => (ker _ _ _).mpr (((ker t z y).mp e).tickStep)
    have actuator (t : T) (i : I) : ∃ d : (Fin n → T) → (Fin n → T),
        ∀ z : State, d (enc t z) = enc t (call (m t i) z) := by
      apply (decoder_iff (enc t) (fun z => enc t (call (m t i) z))).mpr
      exact fun z y e => (ker _ _ _).mpr (((ker t z y).mp e).command i)
    choose out hout using reader
    choose passive hpassive using timer
    choose command hcommand using actuator
    have correct (w : List (Option I)) (t : T) (z : State) :
        onlineRead out passive command t (enc t z) w = observe m t z w := by
      induction w generalizing t z with
      | nil => exact hout t z
      | cons a w ih =>
        cases a with
        | none => rw [onlineRead, observe, hpassive, ih]
        | some i => rw [onlineRead, observe, hcommand, ih]
    exact ⟨enc 0, out, passive, command, fun z w => correct w 0 z⟩

theorem online_installed_price (R : Finset T) (n : ℕ) :
    Online (cabinet R) n ↔ 233 + min 2 R.card ≤ n :=
  (online_iff_fits (Option (Fin 4)) (cabinet R) (repair 1 R) (calendar R) n).trans
    (installed_price R n)

end VolumeII.Plant
