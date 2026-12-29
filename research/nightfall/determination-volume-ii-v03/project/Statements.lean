import OriginalTargets
import VolumeII.NoticeUniform
import VolumeII.MotionUniform
import VolumeII.GraphBacklog
import VolumeII.FiniteReview
import VolumeII.RegisterPrice
import VolumeII.Frontier
import VolumeII.Inspection
import VolumeII.CopyRule
import VolumeII.AdaptiveOrder

/-! Frozen targets for Volume II, edition 0.3. Each proposition states the claim
independently of its proof term. The input lock covers all imported definitions. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 65536
set_option linter.unusedVariables false

-- VolumeII/NoticeUniform.lean
namespace VolumeII.Network
open Plant

-- VolumeII.Network.waitPattern_length
def volumeClaim536 : Prop :=
  ∀ (t : T) (rs : List T),
    (waitPattern t rs).length = rs.length

-- VolumeII.Network.zip_slow
def volumeClaim537 : Prop :=
  ∀ (t : T) (u : Schedule),
    (waitPattern t (u.map Prod.fst)).zip (u.map Prod.snd) = slow t u

-- VolumeII.Network.timed_possible
def volumeClaim538 : Prop :=
  ∀ {ds : List ℕ} {d : ℕ} {u : Schedule} (ok : TimedRecovery ds d u),
    CanRecover u

-- VolumeII.Network.timed_canonical
def volumeClaim539 : Prop :=
  ∀ (u : Schedule) (ok : CanRecover u),
    TimedRecovery (waitPattern 0 (u.map Prod.fst)) 78 u

-- VolumeII.Network.plan_fire_phases
def volumeClaim540 : Prop :=
  ∀ (w : Cuts.Plan) (s : Mask),
    (w.map (fire s)).map Prod.fst = planPhases w

-- VolumeII.Network.uniform_notice_iff
def volumeClaim541 : Prop :=
  ∀ (m b : ℕ),
    UniformNotice m b ↔ PhysicalNotice m b

-- VolumeII.Network.uniform_notice
def volumeClaim542 : Prop :=
  ∀ (k b m : ℕ) (a : 4 ≤ k) (d : k ≤ 8) (l : 2*k ≤ b) (u : b ≤ 2*k+1),
    UniformNotice m b ↔ Covering.messages k ≤ m

-- VolumeII.Network.uniform_notice_iff_cover
def volumeClaim543 : Prop :=
  ∀ (k b m : ℕ) (a : 4 ≤ k) (d : k ≤ 8) (l : 2*k ≤ b) (u : b ≤ 2*k+1),
    UniformNotice m b ↔ ∃ B, Covering.Cover k B ∧ B.card ≤ m

end VolumeII.Network

-- VolumeII/MotionUniform.lean
namespace VolumeII.Network
open Plant

-- VolumeII.Network.execute_planPhases
def volumeClaim544 : Prop :=
  ∀ (h : History),
    (execute h).map Prod.fst = planPhases (h.map Prod.fst).flatten

-- VolumeII.Network.uniform_motion_iff
def volumeClaim545 : Prop :=
  ∀ (z : ℕ) (w : Cuts.Plan),
    (∃ (ds : List ℕ) (d : ℕ), ∀ h : History, allowed z w h →
      TimedRecovery ds d (execute h)) ↔
    (∀ h : History, allowed z w h → CanRecover (execute h))

-- VolumeII.Network.uniform_motion
def volumeClaim546 : Prop :=
  ∀ (z : ℕ) (hz : z ≤ 5),
    IsLeast {n : ℕ | ∃ w : Cuts.Plan, w.length = n ∧
      ∃ (ds : List ℕ) (d : ℕ), ∀ h : History, allowed z w h →
        TimedRecovery ds d (execute h)} (Cuts.price z)

end VolumeII.Network

-- VolumeII/MotionUniform.lean
namespace VolumeII.Plant

-- VolumeII.Plant.online_iff_fits
def volumeClaim547 : Prop :=
  ∀ (I : Type) (m : Menu I) (P : Profile) (hp : Realizes m P) (n : ℕ),
    Online m n ↔ Fits m n

-- VolumeII.Plant.online_installed_price
def volumeClaim548 : Prop :=
  ∀ (R : Finset T) (n : ℕ),
    Online (cabinet R) n ↔ 233 + min 2 R.card ≤ n

end VolumeII.Plant

-- VolumeII/GraphBacklog.lean
namespace VolumeII.Dynamics.Graph

-- VolumeII.Dynamics.Graph.compose
def volumeClaim549 : Prop :=
  ∀ {V E : Type} {G : Model V E} {s : V} {u : V} {v : V} {p : List ℝ} {q : List ℝ} (a : Walk G s u p) (b : Walk G u v q),
    Walk G s v (q ++ p)

-- VolumeII.Dynamics.Graph.split_walk
def volumeClaim550 : Prop :=
  ∀ {V E : Type} {G : Model V E} {s : V} {v : V} {p : List ℝ} {q : List ℝ} {w : List ℝ} (h : Walk G s v w) (eq : w = q ++ p),
    ∃ t, Walk G s t p ∧ Walk G t v q

-- VolumeII.Dynamics.Graph.repeated
def volumeClaim551 : Prop :=
  ∀ {V E : Type} {G : Model V E} {s : V} {u : V} {p : List ℝ} {q : List ℝ} (a : Walk G s u p) (b : Walk G u u q) (n : ℕ),
    ∃ w, Walk G s u w ∧ w.sum = p.sum + (n : ℝ) * q.sum

-- VolumeII.Dynamics.Graph.suffix_test
def volumeClaim552 : Prop :=
  ∀ {V E : Type} (G : Model V E) (s : V) (C : ℝ),
    Fits G s C ↔ ∀ u, Reached G s u → ∀ v w, Walk G u v w → w.sum ≤ C

-- VolumeII.Dynamics.Graph.no_gain
def volumeClaim553 : Prop :=
  ∀ {V E : Type} {G : Model V E} {s : V} {C : ℝ} (h : Fits G s C),
    NoGain G s

-- VolumeII.Dynamics.Graph.distinct_visits
def volumeClaim554 : Prop :=
  ∀ {V E : Type} {G : Model V E} {s : V} {u : V} {v : V} {p : List ℝ} (ng : NoGain G s) (start : Reached G s u) (w : Walk G u v p) (short : ∀ q, Walk G u v q → p.sum ≤ q.sum → p.length ≤ q.length),
    ∃ S : Finset V, p.length + 1 ≤ S.card ∧
      ∀ i ∈ S, ∃ a b, Walk G u i a ∧ Walk G i v b ∧ p = b ++ a

-- VolumeII.Dynamics.Graph.shorten
def volumeClaim555 : Prop :=
  ∀ {V E : Type} {G : Model V E} {s : V} {u : V} {v : V} {p : List ℝ} [Fintype V] (ng : NoGain G s) (start : Reached G s u) (w : Walk G u v p),
    ∃ q, Walk G u v q ∧ p.sum ≤ q.sum ∧ q.length < Fintype.card V

-- VolumeII.Dynamics.Graph.finite_test
def volumeClaim556 : Prop :=
  ∀ {V E : Type} [Fintype V] (G : Model V E) (s : V) (C : ℝ),
    Fits G s C ↔ NoGain G s ∧
      ∀ u, Reached G s u → ∀ v w, Walk G u v w → w.length < Fintype.card V → w.sum ≤ C

-- VolumeII.Dynamics.Graph.length_bound
def volumeClaim557 : Prop :=
  ∀ {V E : Type} {G : Model V E} {u : V} {v : V} {p : List ℝ} [Fintype E] (w : Walk G u v p),
    p.sum ≤ (p.length : ℝ) * ∑ e, |G.weight e|

-- VolumeII.Dynamics.Graph.bounded_iff
def volumeClaim558 : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Model V E) (s : V),
    (∃ C, Fits G s C) ↔ NoGain G s

end VolumeII.Dynamics.Graph

-- VolumeII/FiniteReview.lean
namespace VolumeII.Evidence
open Finset
open scoped Classical

-- VolumeII.Evidence.residual_selection
def volumeClaim559 : Prop :=
  ∀ (I X V : Type) [Fintype I] (A : I → Finset X) (D : I → Finset V) (T : TreeSupports (fun i : {i : I // (D i).Nonempty} => D i.val)) (s : Finset I) (k : ℕ) (robust : joint_survival I X V A D s k) (J : Finset X) (budget : J.card ≤ k),
    ∃ p ⊆ s, p.card ≤ k - J.card + 1 ∧
      ∀ C : Finset V, C.card ≤ k - J.card →
        ∃ i ∈ p, Disjoint J (A i) ∧ Disjoint C (D i)

-- VolumeII.Evidence.exception_count
def volumeClaim560 : Prop :=
  ∀ (X : Type) [Fintype X] (k : ℕ),
    (∑ J ∈ (univ : Finset (Finset X)).filter (fun J => J.card ≤ k),
      (k - J.card + 1)) =
    ∑ n ∈ range (min (Fintype.card X) k + 1),
      Nat.choose (Fintype.card X) n * (k - n + 1)

-- VolumeII.Evidence.exception_compression
def volumeClaim561 : Prop :=
  ∀ (I X V : Type) [Fintype I] [Fintype X] (A : I → Finset X) (D : I → Finset V) (T : TreeSupports (fun i : {i : I // (D i).Nonempty} => D i.val)) (s : Finset I) (k : ℕ) (robust : joint_survival I X V A D s k),
    ∃ p ⊆ s, joint_survival I X V A D p k ∧
      p.card ≤ ∑ n ∈ range (min (Fintype.card X) k + 1),
        Nat.choose (Fintype.card X) n * (k - n + 1)

end VolumeII.Evidence

-- VolumeII/FiniteReview.lean
namespace VolumeII.Control
open Finset
open scoped Classical

-- VolumeII.Control.earlier
def volumeClaim562 : Prop :=
  ∀ (H A : Type) (safe : H → Prop) (legal : H → A → Prop) (next : H → A → H → Prop) (h : H) (n m : ℕ) (le : n ≤ m),
    win safe legal next m h → win safe legal next n h

-- VolumeII.Control.finite_stabilization
def volumeClaim563 : Prop :=
  ∀ (H A : Type) [Fintype H] [Fintype A] (safe : H → Prop) (legal : H → A → Prop) (next : H → A → H → Prop),
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : H, win safe legal next n h ↔
      ∃ S : Set H, h ∈ S ∧ ∀ x ∈ S, safe x ∧
        ∃ a, legal x a ∧ ∀ y, next x a y → y ∈ S

-- VolumeII.Control.loss_certificate
def volumeClaim564 : Prop :=
  ∀ (H A : Type) (safe : H → Prop) (legal : H → A → Prop) (next : H → A → H → Prop) (n : ℕ) (h : H),
    refuted H A safe legal next n h ↔ ¬ win safe legal next n h

end VolumeII.Control

-- VolumeII/RegisterPrice.lean
namespace VolumeII.Plant
open Finset

-- VolumeII.Plant.silent_slot
def volumeClaim565 : Prop :=
  ∀ (n : J → ℕ) (E : ∀ j, T → Fin (n j) → T) (j : J) (h : n j < 1) (k : J),
    E k (bump j k) = E k 0

-- VolumeII.Plant.widthY_iff
def volumeClaim566 : Prop :=
  ∀ (R : Finset T) (j : J) (d : ℕ),
    widthY R j ≤ d ↔ ∀ r ∈ repair 1 R j, r ≠ 0 → 1 ≤ d

-- VolumeII.Plant.individual_iff
def volumeClaim567 : Prop :=
  ∀ (R : Finset T) (c : ℕ) (b x y : J → ℕ),
    Individual R c b x y ↔
      1 ≤ c ∧ (∀ j, 1 ≤ b j) ∧ (∀ j, 1 ≤ x j) ∧ (∀ j, widthY R j ≤ y j)

-- VolumeII.Plant.register_price
def volumeClaim568 : Prop :=
  ∀ (R : Finset T),
    IsLeast {n | ∃ c b x y, Individual R c b x y ∧ n = totalWidth c b x y}
      (if ∃ r ∈ R, r ≠ 0 then 235 else 234)

end VolumeII.Plant

-- VolumeII/Frontier.lean
namespace VolumeII.Frontier
open VolumeII.Supply VolumeII.ExactRisk VolumeII.Cases

-- VolumeII.Frontier.lookup
def volumeClaim569 : Prop :=
  ∀ (m : Fin 64),
    solveOn computed m.val = operatingCosts[m.val]!

-- VolumeII.Frontier.minima
def volumeClaim570 : Prop :=
  (∀ m : Fin 64, pop m.val < 7 ∧ base (pop m.val) ≤ operatingCosts[m.val]!) ∧
    (∀ k : Fin 7, pop (representative k.val).val = k.val)

-- VolumeII.Frontier.by_size
def volumeClaim571 : Prop :=
  ∀ (p : ℝ) (k : Fin 7),
    optimal p k ↔ ∀ j : Fin 7, line p k.val ≤ line p j.val

-- VolumeII.Frontier.slopes
def volumeClaim572 : Prop :=
  (∀ i j : Fin 7, i.val < j.val →
      base i.val - base j.val ≤ ((j.val : ℚ) - i.val) * lower i.val ∧
      ((j.val : ℚ) - i.val) * upper j.val ≤ base i.val - base j.val) ∧
    (∀ i : Fin 7, lower i.val = 0 ∨ ∃ j : Fin 7, i.val < j.val ∧
      base i.val - base j.val = ((j.val : ℚ) - i.val) * lower i.val) ∧
    (∀ j : Fin 7, 0 < j.val → ∃ i : Fin 7, i.val < j.val ∧
      base i.val - base j.val = ((j.val : ℚ) - i.val) * upper j.val)

-- VolumeII.Frontier.crossing
def volumeClaim573 : Prop :=
  ∀ (p : ℝ) (i j : ℕ),
    (line p i ≤ line p j ↔ (base i : ℝ) - base j ≤ ((j : ℝ) - i)*p) ∧
    (line p j ≤ line p i ↔ ((j : ℝ) - i)*p ≤ (base i : ℝ) - base j)

-- VolumeII.Frontier.regions
def volumeClaim574 : Prop :=
  ∀ (p : ℝ) (hp : 0 ≤ p) (k : Fin 7),
    optimal p k ↔ (lower k.val : ℝ) ≤ p ∧ (0 < k.val → p ≤ (upper k.val : ℝ))

-- VolumeII.Frontier.one_never
def volumeClaim575 : Prop :=
  ∀ (p : ℝ) (hp : 0 ≤ p),
    ¬ optimal p 1

end VolumeII.Frontier

-- VolumeII/Inspection.lean
namespace VolumeII.Inspection
open Finset

-- VolumeII.Inspection.receipt
def volumeClaim576 : Prop :=
  ∀ (n : ℕ) (r : Rank n) (B : Finset (Fin n)) (h : B.card < n),
    ∃ y : Fin n, y ∉ B ∧ (∀ x : Fin n, r x < r y → x ∈ B) ∧
      checks n r B = 1 + ((univ.filter fun x => r x < r y).card : ℝ)

-- VolumeII.Inspection.one_first
def volumeClaim577 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)) (ne : S.Nonempty) (r : Rank n),
    (∑ x ∈ S, first n r S x) = 1

-- VolumeII.Inspection.exchange
def volumeClaim578 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)) (x y : Fin n) (hx : x ∈ S) (hy : y ∈ S),
    (∑ r : Rank n, first n r S x) = ∑ r : Rank n, first n r S y

-- VolumeII.Inspection.first_count
def volumeClaim579 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)) (x : Fin n) (hx : x ∈ S),
    (S.card : ℝ) * (∑ r : Rank n, first n r S x) = (Fintype.card (Rank n) : ℝ)

-- VolumeII.Inspection.total_checks
def volumeClaim580 : Prop :=
  ∀ (n : ℕ) (B : Finset (Fin n)),
    (∑ r : Rank n, checks n r B) = (Fintype.card (Rank n) : ℝ) * value n B.card

-- VolumeII.Inspection.uniform_mass
def volumeClaim581 : Prop :=
  ∀ (n : ℕ),
    (∀ r : Rank n, 0 ≤ uniform n r) ∧ (∑ r : Rank n, uniform n r) = 1

-- VolumeII.Inspection.uniform_mean
def volumeClaim582 : Prop :=
  ∀ (n : ℕ) (B : Finset (Fin n)),
    (∑ r : Rank n, uniform n r * checks n r B) = value n B.card

-- VolumeII.Inspection.relabel
def volumeClaim583 : Prop :=
  ∀ (n : ℕ) (B : Finset (Fin n)) (r s : Rank n),
    checks n r (B.map s.toEmbedding) = checks n (s.trans r) B

-- VolumeII.Inspection.fixed_update
def volumeClaim584 : Prop :=
  ∀ (n k : ℕ) (hk : k < n) (p : Rank n → ℝ) (mass : ∑ r, p r = 1),
    ∃ B : Finset (Fin n), B.card = k ∧ value n k ≤ ∑ r, p r * checks n r B

-- VolumeII.Inspection.minimax
def volumeClaim585 : Prop :=
  ∀ (n k : ℕ) (hk : k < n),
    (∀ B : Finset (Fin n), B.card ≤ k →
      (∑ r : Rank n, uniform n r * checks n r B) ≤ value n k) ∧
    (∀ p : Rank n → ℝ, (∀ r, 0 ≤ p r) → (∑ r, p r = 1) →
      ∃ B : Finset (Fin n), B.card = k ∧ value n k ≤ ∑ r, p r * checks n r B)

end VolumeII.Inspection

-- VolumeII/CopyRule.lean
namespace VolumeII.CopyRule
open Finset

-- VolumeII.CopyRule.exhaustive
def volumeClaim586 : Prop :=
  worlds.Nodup ∧ worlds.toFinset = Supply.masks.toFinset

-- VolumeII.CopyRule.input_prior
def volumeClaim587 : Prop :=
  ∀ (v : Fin 4) (u : Fin 16) (h z : Bool),
    (Supply.prior v.val (state u h z) : ℚ) / priorScale v.val =
      baseMass u * (1/2) * ((1 + corr v.val * spin z)/2)

-- VolumeII.CopyRule.input_channels
def volumeClaim588 : Prop :=
  ∀ (v : Fin 4) (i : Fin 6),
    rate v.val i.val =
      if i.val = 2 then (if v.val < 2 then 3/4 else 1/2) else rate 0 i.val

-- VolumeII.CopyRule.input_signs
def volumeClaim589 : Prop :=
  ∀ (u : Fin 16) (h z : Bool),
    (Supply.sign (state u h z) 0 : ℚ) = spin h ∧
    (Supply.sign (state u h z) 2 : ℚ) = spin h * spin z ∧
    (Supply.scores (state u h z)).2 = (Supply.scores (state u true true)).2 ∧
    ∀ i : Fin 6, i.val ≠ 2 →
      Supply.sign (state u h z) i.val = Supply.sign (state u h true) i.val

-- VolumeII.CopyRule.branch_const
def volumeClaim590 : Prop :=
  ∀ (t a : ℚ),
    branch t (fun _ => a) = a

-- VolumeII.CopyRule.omit_sensor
def volumeClaim591 : Prop :=
  ∀ (t r r' : ℚ) (s : ℕ) (co : Bool) (no : s.testBit 2 = false),
    risk t r s co = risk t r' s co

-- VolumeII.CopyRule.omit_leaf
def volumeClaim592 : Prop :=
  ∀ (t r t' r' : ℚ) (s y : ℕ) (g : ℚ → ℚ) (no : s.testBit 2 = false),
    moment t r s y true g = moment t' r' s y true g

-- VolumeII.CopyRule.omit_continuity
def volumeClaim593 : Prop :=
  ∀ (t r t' r' : ℚ) (s : ℕ) (no : s.testBit 2 = false),
    risk t r s true = risk t' r' s true

-- VolumeII.CopyRule.isolated
def volumeClaim594 : Prop :=
  ∀ (s y : ℕ) (u : Fin 16) (h : Bool) (small : s = 4 ∨ s = 5),
    leaves s y u h = 1

-- VolumeII.CopyRule.factor
def volumeClaim595 : Prop :=
  ∀ (t r : ℚ) (s y : ℕ) (g : ℚ → ℚ) (small : s = 4 ∨ s = 5),
    moment t r s y true g = reading t r s y * baseline g

-- VolumeII.CopyRule.reading_sum
def volumeClaim596 : Prop :=
  ∀ (t r : ℚ) (s : ℕ) (small : s = 4 ∨ s = 5),
    ∑ y ∈ replies s, reading t r s y = 1

-- VolumeII.CopyRule.scale_residual
def volumeClaim597 : Prop :=
  ∀ (w m b c : ℚ),
    residual (w*m) (w*b) (w*c) = w * residual m b c

-- VolumeII.CopyRule.unconditional_value
def volumeClaim598 : Prop :=
  baseline (fun _ => 1) = 1 ∧ unconditional = 221/576

-- VolumeII.CopyRule.independent
def volumeClaim599 : Prop :=
  ∀ (t r : ℚ) (s : ℕ) (small : s = 4 ∨ s = 5),
    risk t r s true = unconditional

-- VolumeII.CopyRule.continuity_copy
def volumeClaim600 : Prop :=
  ∀ (t r t' r' : ℚ) (s : ℕ) (ok : reusable s = true),
    risk t r s true = risk t' r' s true

-- VolumeII.CopyRule.prospective
def volumeClaim601 : Prop :=
  ∀ (v s : ℕ) (co : Bool) (step : v = 1 ∨ v = 2 ∨ v = 3) (ok : keep v s co = true),
    entry v s co = entry (v-1) s co

-- VolumeII.CopyRule.panel_counts
def volumeClaim602 : Prop :=
  pool.Nodup ∧ pool.length = 42 ∧
    (pool.filter (fun s => s.testBit 2)).length = 16 ∧
    (pool.filter (fun s => !s.testBit 2)).length = 26 ∧
    (pool.filter reusable).length = 28 ∧
    (flags 1, flags 2, flags 3) = (0,32,84) ∧
    (copies 1, copies 2, copies 3) = (84,54,28)

end VolumeII.CopyRule

-- VolumeII/AdaptiveOrder.lean
namespace VolumeII.Inspection
open Finset

-- VolumeII.Inspection.negative_path
def volumeClaim603 : Prop :=
  ∀ (n : ℕ) (p : Policy n) (hp : Causal n p) (B : Finset (Fin n)) (a : Fin n → Bool) (t : Fin n) (prior : ∀ j : Fin n, j < t → a j = false),
    FirstAt n (p a) B t ↔ FirstAt n (p (fun _ => false)) B t

-- VolumeII.Inspection.order_path
def volumeClaim604 : Prop :=
  ∀ (n : ℕ) (r : Rank n) (B : Finset (Fin n)) (hb : B.card < n),
    ∃ t : Fin n, FirstAt n r B t ∧ checks n r B = queryCount n t

-- VolumeII.Inspection.adaptive_path
def volumeClaim605 : Prop :=
  ∀ (n : ℕ) (p : Policy n) (hp : Causal n p) (B : Finset (Fin n)) (hb : B.card < n),
    (∃ (a : Fin n → Bool) (t : Fin n), Transcript n p B a t) ∧
    ∀ (a : Fin n → Bool) (t : Fin n), Transcript n p B a t →
      checks n (p (fun _ => false)) B = queryCount n t

-- VolumeII.Inspection.adaptive_lower
def volumeClaim606 : Prop :=
  ∀ (n k : ℕ) (hk : k < n) (U : Type) [Fintype U] (p : U → Policy n) (hp : ∀ u : U, Causal n (p u)) (q : U → ℝ) (mass : ∑ u, q u = 1),
    ∃ B : Finset (Fin n), B.card = k ∧
      ∀ (a : U → Fin n → Bool) (t : U → Fin n),
        (∀ u : U, Transcript n (p u) B (a u) (t u)) →
          value n k ≤ ∑ u, q u * queryCount n (t u)

end VolumeII.Inspection
