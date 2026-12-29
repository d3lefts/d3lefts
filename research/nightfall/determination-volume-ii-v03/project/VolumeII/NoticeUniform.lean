import VolumeII.Physical

/-! One schedule per message, including its passive waits. The effective hit
sets vary with outages. No delay or stopping time needs to depend on them. -/
namespace VolumeII.Network
open Plant

def planPhases (w : Cuts.Plan) : List T :=
  w.map fun p => (p.1 : T)

def waitPattern (t : T) : List T → List ℕ
  | [] => []
  | r :: rs => wait t r :: waitPattern r rs

theorem waitPattern_length (t : T) (rs : List T) :
    (waitPattern t rs).length = rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [waitPattern, List.length_cons, List.length_cons, ih]

theorem zip_slow (t : T) (u : Schedule) :
    (waitPattern t (u.map Prod.fst)).zip (u.map Prod.snd) = slow t u := by
  induction u generalizing t with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨r, e⟩ := p
    change (wait t r, e) :: ((waitPattern r (u.map Prod.fst)).zip (u.map Prod.snd)) =
      (wait t r, e) :: slow r u
    rw [ih]

/-- The pre-call delays and the final wait are fixed inputs. Every delay
is used once. Only the hit sets are supplied by the effective execution. -/
def TimedRecovery (ds : List ℕ) (d : ℕ) (u : Schedule) : Prop :=
  ds.length = u.length ∧ phases 0 (ds.zip (u.map Prod.snd)) = u ∧
    ∀ z y, recordEq z y d (ds.zip (u.map Prod.snd)) → z = y

theorem timed_possible {ds : List ℕ} {d : ℕ} {u : Schedule}
    (ok : TimedRecovery ds d u) : CanRecover u :=
  ⟨ds.zip (u.map Prod.snd), d, ok.2.1, ok.2.2⟩

theorem timed_canonical (u : Schedule) (ok : CanRecover u) :
    TimedRecovery (waitPattern 0 (u.map Prod.fst)) 78 u := by
  unfold TimedRecovery
  rw [waitPattern_length, List.length_map, zip_slow]
  exact ⟨rfl, realizes 0 u, fun z y h =>
    (wait_optimal u).mp ok z y ((actual 0 u z y).mp h)⟩

theorem plan_fire_phases (w : Cuts.Plan) (s : Mask) :
    (w.map (fire s)).map Prod.fst = planPhases w := by
  rw [List.map_map]
  rfl

/-- Both the preceding waits and the final wait are selected with the
codebook, before the reporter sees the stationary live set. -/
def UniformNotice (m b : ℕ) : Prop :=
  ∃ (A : Finset Cuts.Plan) (ds : Cuts.Plan → List ℕ) (d : Cuts.Plan → ℕ),
    A.card ≤ m ∧ (∀ w ∈ A, w.length ≤ b) ∧
    ∀ s : Mask, 4 ≤ s.card → ∃ w ∈ A, TimedRecovery (ds w) (d w) (w.map (fire sᶜ))

theorem uniform_notice_iff (m b : ℕ) : UniformNotice m b ↔ PhysicalNotice m b := by
  constructor
  · rintro ⟨A, ds, d, n, cap, ok⟩
    refine ⟨A, n, cap, ?_⟩
    intro s hs
    obtain ⟨w, mw, h⟩ := ok s hs
    exact ⟨w, mw, timed_possible h⟩
  · rintro ⟨A, n, cap, ok⟩
    refine ⟨A, fun w => waitPattern 0 (planPhases w), fun _ => 78, n, cap, ?_⟩
    intro s hs
    obtain ⟨w, mw, h⟩ := ok s hs
    have witness := timed_canonical (w.map (fire sᶜ)) h
    rw [plan_fire_phases] at witness
    exact ⟨w, mw, witness⟩

theorem uniform_notice (k b m : ℕ) (a : 4 ≤ k) (d : k ≤ 8)
    (l : 2*k ≤ b) (u : b ≤ 2*k+1) :
    UniformNotice m b ↔ Covering.messages k ≤ m :=
  (uniform_notice_iff m b).trans (physical_notice k b m a d l u)

theorem uniform_notice_iff_cover (k b m : ℕ) (a : 4 ≤ k) (d : k ≤ 8)
    (l : 2*k ≤ b) (u : b ≤ 2*k+1) :
    UniformNotice m b ↔ ∃ B, Covering.Cover k B ∧ B.card ≤ m :=
  (uniform_notice k b m a d l u).trans
    ((Covering.theorem19_1 k b m a d l u).symm.trans (Covering.message_iff k b m d l u))

end VolumeII.Network
