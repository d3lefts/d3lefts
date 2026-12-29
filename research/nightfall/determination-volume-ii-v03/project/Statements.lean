import Nightfall
import VolumeII.NoticeUniform
import VolumeII.MotionUniform
import VolumeII.GraphBacklog
import VolumeII.FiniteReview
import VolumeII.RegisterPrice

/-! Frozen targets for Volume II, edition 0.3. Each proposition states the claim
independently of its proof term. The input lock covers all imported definitions. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 65536
set_option linter.unusedVariables false

-- VolumeII/Accept.lean
namespace VolumeII.Bench
open Questions Panel Finset

-- VolumeII.Bench.conclude
def volumeClaim001 : Prop :=
  ∀ {n w N k d : ℕ} {J M l : List ℕ} {p : Plan} {ps es : List (ℕ × ℕ)} (source : families n = (J,M)) (setup : (queries n).length = w ∧ columns n = l ∧ es.map Prod.fst = l ∧
      l.toFinset.card = k ∧ ps.length = N) (depth : legal w p d = true ∧ leaves p = ps.length) (instances : witnesses ps J M) (separate : Bench.unique (presented ps) l) (pairs : necessary (presented ps) es) (ok : fits p J M) (lower : ∀ h, Tree (bit w) h (presented ps).toFinset → d ≤ h),
    Metrics n N k d

-- VolumeII.Bench.adversary
def volumeClaim002 : Prop :=
  ∀ {xs others : List ℕ} {truth d w : ℕ} (hard : truth ∈ xs ∧ others ⊆ xs ∧ truth ∉ others ∧
      others.toFinset.card = d ∧ ∀ i : Fin w,
      (others.toFinset.filter fun x => bit w i x ≠ bit w i truth).card ≤ 1),
    ∀ h, Tree (bit w) h xs.toFinset → d ≤ h

-- VolumeII.Bench.capacity
def volumeClaim003 : Prop :=
  ∀ {ps : List (ℕ × ℕ)} {l : List ℕ} {w : ℕ} (unique : Bench.unique (presented ps) l) (size : ps.length = 36),
    ∀ h, Tree (bit w) h (presented ps).toFinset → 6 ≤ h

end VolumeII.Bench

-- VolumeII/Adjoint.lean
namespace VolumeII.Dual
open Plant Arrival Packed Parity Commands Clock Deadline Finset
open Cases (Row add)

-- VolumeII.Dual.reflected
def volumeClaim004 : Prop :=
  ∀ {r a : VolumeII.Cases.Row} {s t k : ℕ} {i : VolumeII.Parity.Label} {h : VolumeII.Arrival.Pattern} (vr : valid r) (va : valid a) (j : J) (hk : k < 156) (hit : h t j = true ↔ s.testBit i.val = true ∧ i ∈ Network.contacts j),
    valid (reflectAt r a s t i) ∧
    Packed.read (reflectAt r a s t i) (156*j.val+k) =
    if h t j then Packed.read r (156*(t+j.val)+k) - Packed.read a (156*j.val+k)
    else Packed.read a (156*j.val+k)

-- VolumeII.Dual.pairing
def volumeClaim005 : Prop :=
  ∀ {r : VolumeII.Cases.Row} {s u n k : ℕ} {l : VolumeII.Commands.Script} {h : VolumeII.Arrival.Pattern} (v : Input) (j : J) (vr : valid r) (hk : k < 156) (f : timed n u l) (b : obeys h s u l),
    valid (pull r s u l).1 ∧ valid (pull r s u l).2 ∧
    Packed.read (pull r s u l).1 (156*j.val+k)*homogeneous h v j u +
    Packed.read (pull r s u l).2 (156*j.val+k)*(v j).2 =
    ∑ t ∈ Ico u n, Packed.read r (156*(t+j.val)+k) * impulse h v t j

end VolumeII.Dual

-- VolumeII/Alarm.lean
namespace VolumeII.Alarm
open Finset

-- VolumeII.Alarm.fold
def volumeClaim006 : Prop :=
  ∀ (l : List ℕ) (r : ℕ) (k : r < 10000),
    l.foldr min 10000 ≤ r ↔ ∃ a ∈ l, a ≤ r

-- VolumeII.Alarm.exact_cost
def volumeClaim007 : Prop :=
  ∀ (m n : ℕ) (l : Pool) (r : ℕ) (k : r < 10000),
    cost m n l ≤ r ↔ ∃ a ≤ r, Tree m n l a

-- VolumeII.Alarm.optima
def volumeClaim008 : Prop :=
  4*cost 3 3 (worlds false) = 7*mass (worlds false) ∧
    2*cost 4 4 (worlds false) = 3*mass (worlds false) ∧
    4*cost 4 4 (worlds true) = 7*mass (worlds true)

-- VolumeII.Alarm.prune
def volumeClaim009 : Prop :=
  ∀ {m n a : ℕ} {l : Pool} (tree : Tree m n l a) (U : Finset ℕ) (invariant : FixedOutside l m U),
    ∃ b ≤ a, Tree m U.card l b

-- VolumeII.Alarm.optimum
def volumeClaim010 : Prop :=
  ∀ (m : ℕ) (l : Pool) (h : cost m m l < 10000),
    IsLeast {a | ∃ n, Tree m n l a} (cost m m l)

end VolumeII.Alarm

-- VolumeII/Allocation.lean
namespace VolumeII.Placement
open Finset

-- VolumeII.Placement.tolerates
def volumeClaim011 : Prop :=
  ∀ {I : Type} [DecidableEq I] (bank : ℕ → Finset I) (dis : ∀ i j, i ≠ j → Disjoint (bank i) (bank j)) (t g f : ℕ),
    (∀ s ⊆ range (t+g), s.card = t → ∀ D, D.card ≤ f → (kept bank s D).Nonempty) ↔
      Holds t g f (fun j => (bank j).card)

-- VolumeII.Placement.remaining
def volumeClaim012 : Prop :=
  ∀ {I : Type} [DecidableEq I] (pool asked : Finset I),
    negative pool asked false ↔
      (∀ i ∈ pool, i ∉ asked → ∀ j ∈ pool, j ∉ asked → i = j)

-- VolumeII.Placement.health
def volumeClaim013 : Prop :=
  ∀ {I : Type} [DecidableEq I] (pool : Finset I) (receipt : Bool),
    IsLeast {n | ∃ q ⊆ pool, q.card = n ∧ negative pool q receipt}
      (pool.card - (if receipt then 0 else 1))

-- VolumeII.Placement.inspect
def volumeClaim014 : Prop :=
  ∀ {I : Type} (pool asked : Finset I) (k : ℕ) (sub : asked ⊆ pool),
    (∀ invalid ⊆ pool, invalid.card ≤ k → ∃ i ∈ asked, i ∉ invalid) ↔ k+1 ≤ asked.card

end VolumeII.Placement

-- VolumeII/Announced.lean
namespace VolumeII.Arrival
open Finset Deadline Parity

-- VolumeII.Arrival.needs_two
def volumeClaim015 : Prop :=
  ∀ {n : ℕ} {s : Mask} {w : Plan} (h : FitsRows w Network.contacts n s) (i : Label) (p : Branch) (alone : ∀ k ∈ s, k ∈ Network.contacts p → k = i),
    2 ≤ (w i).card

-- VolumeII.Arrival.announced_deadline
def volumeClaim016 : Prop :=
  ∀ {n calls : ℕ} {w : Plan} {s : Mask} (four : s.card = 4) (budget : paid w ≤ calls) (recover : lossless (mask w s) n),
    8 ≤ calls ∧ 234 ≤ n ∧ 242 ≤ calls+n

end VolumeII.Arrival

-- VolumeII/Arrival.lean
namespace VolumeII.Arrival
open Finset Plant Deadline

-- VolumeII.Arrival.emission
def volumeClaim017 : Prop :=
  ∀ (h : Pattern) (z : State) (q : ℕ),
    readout h z (q+1) = readout h z q + emit h z q

-- VolumeII.Arrival.post_eq
def volumeClaim018 : Prop :=
  ∀ (h : Pattern) (z : State) (t : ℕ) (j : J),
    (post h z t).s j = (run h z t).s j + inject h z t j

-- VolumeII.Arrival.travel
def volumeClaim019 : Prop :=
  ∀ (h : Pattern) (z : State) (q k : ℕ) (l : k ≤ q),
    emit h z q = (post h z (q-k)).s (k:J) + sumTo (inject h z) q k

-- VolumeII.Arrival.rotation_identity
def volumeClaim020 : Prop :=
  ∀ (h : Pattern) (z : State) (q : ℕ),
    emit h z q = echo h z q + sumTo (inject h z) q (width q)

-- VolumeII.Arrival.pair_motion
def volumeClaim021 : Prop :=
  ∀ {h : Pattern} {z w : State} {q : ℕ} (a : agree h z w q) (j : J),
    (run h z q).x j - (run h w q).x j =
      homogeneous h (initial z) j q - homogeneous h (initial w) j q ∧
    (run h z q).y j - (run h w q).y j = z.y j - w.y j

-- VolumeII.Arrival.comparison
def volumeClaim022 : Prop :=
  ∀ {h : Pattern} {z w : State} {q : ℕ} (a : agree h z w q),
    emit h z q - emit h w q = (echo h z q - echo h w q) +
      (K h (initial z) q - K h (initial w) q)

-- VolumeII.Arrival.emit_same
def volumeClaim023 : Prop :=
  ∀ {h : Pattern} {z w : State} {N : ℕ} (a : agree h z w N) (q : ℕ) (l : q < N),
    emit h z q = emit h w q

end VolumeII.Arrival

-- VolumeII/Base.lean
namespace VolumeII

-- VolumeII.decoder_iff
def volumeClaim024 : Prop :=
  ∀ {X Y Z : Type} [Nonempty Z] (o : X → Y) (t : X → Z),
    (∃ d : Y → Z, ∀ x, d (o x) = t x) ↔ Determines o t

-- VolumeII.blocking_pair
def volumeClaim025 : Prop :=
  ∀ {X Y Z : Type} (o : X → Y) (t : X → Z) (x y : X) (same : o x = o y) (conflict : t x ≠ t y),
    ¬ Determines o t

-- VolumeII.minimum_symbols
def volumeClaim026 : Prop :=
  ∀ {X Y Z : Type} [Fintype Y] [Fintype Z] (o : X → Y) (t : X → Z) (onto : Function.Surjective t) (h : Determines o t),
    Fintype.card Z ≤ Fintype.card Y

end VolumeII

-- VolumeII/Calendar.lean
namespace VolumeII.Plant
open Finset
open Cases (circuit)

-- VolumeII.Plant.wire_old
def volumeClaim027 : Prop :=
  ∀ (j : VolumeII.Plant.J),
    ∀ j : J, j ≠ 1 → ∃ i, old i j = true

-- VolumeII.Plant.wire_hidden
def volumeClaim028 : Prop :=
  ∀ (i : Fin 4),
    ∀ i, old i 1 = false

-- VolumeII.Plant.wire_new
def volumeClaim029 : Prop :=
  restored 1 = true

-- VolumeII.Plant.calendar
def volumeClaim030 : Prop :=
  ∀ (R : Finset T),
    Realizes (cabinet R) (repair 1 R)

-- VolumeII.Plant.installed_price
def volumeClaim031 : Prop :=
  ∀ (R : Finset T) (n : ℕ),
    Fits (cabinet R) n ↔ 233 + min 2 R.card ≤ n

-- VolumeII.Plant.nine_preparations
def volumeClaim032 : Prop :=
  ∀ (x y a b : T),
    Same (cabinet ∅) 0 (hidden x y) (hidden a b)

-- VolumeII.Plant.distinct
def volumeClaim033 : Prop :=
  Function.Injective (fun p : T × T => hidden p.1 p.2)

-- VolumeII.Plant.closing
def volumeClaim034 : Prop :=
  ∀ (R : Finset T),
    Same (cabinet R) 0 (hidden 0 0) (hidden 0 1) ↔ ∀ r ∈ R, r = 0

-- VolumeII.Plant.separate_iff
def volumeClaim035 : Prop :=
  ∀ (R : Finset T) (b x y : ℕ),
    Separate R b x y ↔ 1 ≤ b ∧ 1 ≤ x ∧ (∀ r ∈ R, r ≠ 0 → 1 ≤ y)

-- VolumeII.Plant.separate_price
def volumeClaim036 : Prop :=
  ∀ (R : Finset T),
    IsLeast {n | ∃ b x y, Separate R b x y ∧ n = 232+b+x+y}
      (if ∃ r ∈ R, r ≠ 0 then 235 else 234)

end VolumeII.Plant

-- VolumeII/Catalog.lean
namespace VolumeII.Bench
open Panel Finset Questions

-- VolumeII.Bench.test_bits
def volumeClaim037 : Prop :=
  ∀ (l : List ℕ) (i : ℕ),
    (tests l).testBit i = true ↔ i ∈ l

-- VolumeII.Bench.projection
def volumeClaim038 : Prop :=
  ∀ {l : List ℕ} {x y : ℕ} (h : ∀ i ∈ l.toFinset, x.testBit i = y.testBit i),
    project l x = project l y

-- VolumeII.Bench.fits_append
def volumeClaim039 : Prop :=
  ∀ (p : Plan) (J K M : List ℕ),
    fits p (J++K) M = (fits p J M && fits p K M)

-- VolumeII.Bench.upper
def volumeClaim040 : Prop :=
  ∀ {p : Plan} {J M : List ℕ} {w d : ℕ} (h : legal w p d) (ok : fits p J M),
    Tree (bit w) d (complete J M) ∧ (complete J M).card ≤ leaves p

-- VolumeII.Bench.realizes
def volumeClaim041 : Prop :=
  ∀ {ps : List (ℕ × ℕ)} {J M : List ℕ} (ok : witnesses ps J M),
    (presented ps).toFinset ⊆ complete J M

-- VolumeII.Bench.census
def volumeClaim042 : Prop :=
  ∀ {ps : List (ℕ × ℕ)} {J M l : List ℕ} {p : Plan} {w d : ℕ} (h : legal w p d) (ok : fits p J M) (witness : witnesses ps J M) (distinct : unique (presented ps) l) (size : leaves p = ps.length),
    Tree (bit w) d (complete J M) ∧ (complete J M).card = ps.length ∧
    complete J M = (presented ps).toFinset ∧ observed (complete J M) l.toFinset

-- VolumeII.Bench.force
def volumeClaim043 : Prop :=
  ∀ {xs : List ℕ} {es : List (ℕ × ℕ)} {sel : Finset ℕ} (pairs : necessary xs es) (h : observed xs.toFinset sel),
    (es.map Prod.fst).toFinset ⊆ sel

end VolumeII.Bench

-- VolumeII/Certificates.lean
namespace VolumeII.Packed
open Finset Deadline Arrival Parity
open Cases (Word announced fixed)

-- VolumeII.Packed.certified_sound
def volumeClaim044 : Prop :=
  ∀ {n b : ℕ} {w : Word} {s : Mask} (t : 78 ≤ n) (h : certified n b w s),
    paid (scheduled w) ≤ b ∧ legalPlan n (scheduled w) ∧ lossless (mask (scheduled w) s) n

-- VolumeII.Packed.unused
def volumeClaim045 : Prop :=
  ∀ {w : Plan} {s r : Mask} (inc : s ⊆ r) (u : ∀ i, i ∉ s → w i = ∅),
    mask w s = mask w r

-- VolumeII.Packed.theorem18_1
def volumeClaim046 : Prop :=
  ∀ (pass : namedTest),
    IsLeast {d | NamedBudget d} 242

-- VolumeII.Packed.fixed_upper
def volumeClaim047 : Prop :=
  ∀ {n b : ℕ} {w : Word} (t : 78 ≤ n) (pass : allTest n b w),
    FixedBudget b (b+n)

-- VolumeII.Packed.theorem18_2
def volumeClaim048 : Prop :=
  ∀ (short : allTest 256 16 fixed[0]!.2) (fast : allTest 237 21 fixed[5]!.2),
    IsLeast {b | ∃ d, FixedBudget b d} 16 ∧ FixedBudget 16 272 ∧
    FixedBudget 21 258 ∧ ∀ b d, FixedBudget b d → 252 ≤ d

end VolumeII.Packed

-- VolumeII/Clock.lean
namespace VolumeII.Clock
open Plant Arrival Packed Parity Commands Finset Deadline

-- VolumeII.Clock.inactive
def volumeClaim049 : Prop :=
  ∀ {l : Script} {u n t : ℕ} (f : timed n u l) (lt : t < u) (s : Mask) (j : J),
    mask (Commands.normalize l) s t j = false

-- VolumeII.Clock.instructions
def volumeClaim050 : Prop :=
  ∀ {l : Script} {u n : ℕ} (f : timed n u l),
    legalPlan n (Commands.normalize l)

-- VolumeII.Clock.restricted
def volumeClaim051 : Prop :=
  ∀ {l : Script} {s : ℕ} (h : l.all fun p => s.testBit p.2.val),
    ∀ i, i ∉ survivors s → Commands.normalize l i = ∅

-- VolumeII.Clock.advance
def volumeClaim052 : Prop :=
  ∀ {u n t s : ℕ} {h : VolumeII.Arrival.Pattern} {i : VolumeII.Parity.Label} {l : VolumeII.Commands.Script} (f : timed n u ((t,i)::l)) (b : obeys h s u ((t,i)::l)) (j : J),
    (∀ a, u ≤ a → a < t → h a j = false) ∧
    (h t j = true ↔ s.testBit i.val = true ∧ i ∈ Network.contacts j) ∧
    obeys h s (t+1) l

-- VolumeII.Clock.drift
def volumeClaim053 : Prop :=
  ∀ {u t : ℕ} {h : VolumeII.Arrival.Pattern} (v : Input) (j : J) (ut : u ≤ t) (no : ∀ a, u ≤ a → a < t → h a j = false),
    homogeneous h v j t = homogeneous h v j u + ((t-u : ℕ):T)*(v j).2

-- VolumeII.Clock.isolate
def volumeClaim054 : Prop :=
  ∀ {u n t : ℕ} {h : VolumeII.Arrival.Pattern} (v : Input) (j : J) (f : ℕ → T) (ut : u ≤ t) (tn : t < n) (no : ∀ a, u ≤ a → a < t → h a j = false),
    (∑ a ∈ Ico u n, f a * impulse h v a j) =
    f t * impulse h v t j + ∑ a ∈ Ico (t+1) n, f a * impulse h v a j

end VolumeII.Clock

-- VolumeII/Commands.lean
namespace VolumeII.Commands
open Finset Parity Deadline Plant Arrival

-- VolumeII.Commands.charge_step
def volumeClaim055 : Prop :=
  ∀ (w : Plan) (p : Ticket),
    paid (toggle p w) ≤ paid w + 1

-- VolumeII.Commands.budget
def volumeClaim056 : Prop :=
  ∀ (l : Script),
    paid (normalize l) ≤ l.length

-- VolumeII.Commands.bit_flip
def volumeClaim057 : Prop :=
  ∀ (x : Bit),
    x+1 = 0 ↔ x ≠ 0

-- VolumeII.Commands.step
def volumeClaim058 : Prop :=
  ∀ (p : Ticket) (w : Plan) (s : Mask) (t : ℕ) (j : J),
    mask (toggle p w) s t j = (paidCall s t p j ^^ mask w s t j)

-- VolumeII.Commands.compose
def volumeClaim059 : Prop :=
  ∀ (a b : J → Bool) (z : State),
    call b (call a z) = call (fun j => a j ^^ b j) z

-- VolumeII.Commands.normalized
def volumeClaim060 : Prop :=
  ∀ (l : Script) (s : Mask) (t : ℕ) (z : State),
    actual l s t z = call (mask (normalize l) s t) z

-- VolumeII.Commands.fixed
def volumeClaim061 : Prop :=
  ∀ (l : Script) (n : ℕ) (h : ∀ s : Mask, 4 ≤ s.card → lossless (mask (normalize l) s) n),
    16 ≤ l.length ∧ 252 ≤ l.length+n

-- VolumeII.Commands.announced
def volumeClaim062 : Prop :=
  ∀ (l : Script) (n : ℕ) (s : Mask) (four : s.card = 4) (h : lossless (mask (normalize l) s) n),
    8 ≤ l.length ∧ 234 ≤ n ∧ 242 ≤ l.length+n

end VolumeII.Commands

-- VolumeII/Complete.lean
namespace VolumeII.Checked
open Packed Decoders Arrival Parity

-- VolumeII.Checked.theorem18_1
def volumeClaim063 : Prop :=
  IsLeast {d | NamedBudget d} 242

-- VolumeII.Checked.at16
def volumeClaim064 : Prop :=
  FixedBudget 16 272

-- VolumeII.Checked.at17
def volumeClaim065 : Prop :=
  FixedBudget 17 267

-- VolumeII.Checked.at18
def volumeClaim066 : Prop :=
  FixedBudget 18 266

-- VolumeII.Checked.at19
def volumeClaim067 : Prop :=
  FixedBudget 19 260

-- VolumeII.Checked.at20
def volumeClaim068 : Prop :=
  FixedBudget 20 259

-- VolumeII.Checked.at21
def volumeClaim069 : Prop :=
  FixedBudget 21 258

-- VolumeII.Checked.atControl
def volumeClaim070 : Prop :=
  FixedBudget 16 280

-- VolumeII.Checked.theorem18_2
def volumeClaim071 : Prop :=
  IsLeast {b | ∃ d, FixedBudget b d} 16 ∧ FixedBudget 16 272 ∧
    FixedBudget 21 258 ∧ ∀ b d, FixedBudget b d → 252 ≤ d

-- VolumeII.Checked.decoder_controls
def volumeClaim072 : Prop :=
    let z := choices[0]!
    let r := z.2.2
    Dual.audit 234 z.1 z.2.1 r = true ∧
    Dual.audit 233 z.1 z.2.1 r = false ∧
    Dual.audit 234 z.1 z.2.1 (r.1 ^^^ (1 <<< (78*156)),r.2) = false ∧
    Dual.audit 234 z.1 z.2.1 (r.1 ||| 1,r.2) = false ∧
    Dual.audit 234 z.1 z.2.1 r.swap = false ∧
    Dual.audit 234 0 z.2.1 r = false

end VolumeII.Checked

-- VolumeII/Contacts.lean
namespace VolumeII.Network
open Plant Cuts Finset

-- VolumeII.Network.large
def volumeClaim073 : Prop :=
  ∀ (j : VolumeII.Plant.J),
    ∀ j, 5 ≤ (contacts j).card

-- VolumeII.Network.all_five
def volumeClaim074 : Prop :=
  ∀ (s : Finset VolumeII.Cuts.L),
    ∀ s ∈ (univ : Finset L).powersetCard 5, ∃ j, contacts j = s

end VolumeII.Network

-- VolumeII/Control.lean
namespace VolumeII.Control
open Finset

-- VolumeII.Control.guard
def volumeClaim075 : Prop :=
  ∀ {H I : Type} (changed : H → I → Prop) (bad : H → Prop) (J : Finset I),
    (∃ allow : (I → Prop) → Prop, allow (fun _ => False) ∧
       ∀ h, bad h → ¬allow (fun i => i ∈ J ∧ changed h i)) ↔
    ∀ h, bad h → ∃ i ∈ J, changed h i

-- VolumeII.Control.votes
def volumeClaim076 : Prop :=
  ∀ {H I Y : Type} (o : I → H → Y) (ok : H → Prop),
    (∃ allow : I → Y → Prop, ∀ x, ok x ↔ ∀ i, allow i (o i x)) ↔
    ∀ x, ¬ ok x → ∃ i, ∀ y, o i y = o i x → ¬ok y

-- VolumeII.Control.journal
def volumeClaim077 : Prop :=
  ∀ {I X Y Z C : Type} [Nonempty Z] (o : I → X → Y) (t : I → X → Z) (j : X → C),
    (∃ d : I → C × Y → Z, ∀ i x, d i (j x,o i x) = t i x) ↔
    ∀ x y, conflict o t x y → j x ≠ j y

-- VolumeII.Control.stable
def volumeClaim078 : Prop :=
  ∀ {A X Y : Type} (step : A → X → X) (out : X → Y) (x y : X) (h : run step out x = run step out y) (a : A),
    run step out (step a x) = run step out (step a y)

-- VolumeII.Control.minimal
def volumeClaim079 : Prop :=
  ∀ {A X Y C : Type} (step : A → X → X) (out : X → Y) (mem : X → C) (readable : Determines mem out) (update : ∀ a, Determines mem (mem ∘ step a)),
    Determines mem (run step out)

-- VolumeII.Control.winning_policy
def volumeClaim080 : Prop :=
  ∀ {H A : Type} [Fintype A] (safe : H → Prop) (legal : H → A → Prop) (next : H → A → H → Prop) (h : H),
    (∀ n, win safe legal next n h) ↔
    ∃ S : Set H, h ∈ S ∧ ∀ x ∈ S, safe x ∧ ∃ a, legal x a ∧ ∀ k, next x a k → k ∈ S

-- VolumeII.Control.knowledge_gap
def volumeClaim081 : Prop :=
  (∀ x : Bool, ∃ a : Bool, a = x) ∧ ¬∃ a : Bool, ∀ x : Bool, a = x

-- VolumeII.Control.release
def volumeClaim082 : Prop :=
  ∀ {I X Z : Type} [DecidableEq I] {Y : I → Type} (U : Finset I) (s t : ℕ) (reports : X → R4.LetterSet Y) (target : X → Z) (reason : Finset I → Prop) (ne : ∀ x i, (reports x i).Nonempty),
    ((∀ x y, target x ≠ target y → ¬∃ r, R4.Accepted U s t (reports x) r ∧
      R4.Accepted U s t (reports y) r) ∧
      (∀ D ⊆ U, D.card ≤ s → reason (U \ D))) ↔
    ((∀ x y, target x ≠ target y → s+2*t < (R4.differences U (reports x) (reports y)).card) ∧
      (∀ D ⊆ U, ¬reason (U \ D) → s < D.card))

end VolumeII.Control

-- VolumeII/Covering.lean
namespace VolumeII.Covering
open Finset

-- VolumeII.Covering.outsize
def volumeClaim083 : Prop :=
  ∀ (s : S),
    (out s).card = 8-s.card

-- VolumeII.Covering.fresh
def volumeClaim084 : Prop :=
  ∀ {x : P} {s : S} (h : x ∈ out s),
    (insert x s).card = s.card+1

-- VolumeII.Covering.incidence
def volumeClaim085 : Prop :=
  ∀ {k : ℕ} {B : Finset VolumeII.Covering.S} (h : Cover k B) (s : S),
    ∑ x ∈ out s, degree B (insert x s) = (k-s.card)*degree B s

-- VolumeII.Covering.seeds
def volumeClaim086 : Prop :=
  ∀ {k : ℕ} {B : Finset VolumeII.Covering.S} (h : Cover k B),
    LB B 4 1

-- VolumeII.Covering.descent
def volumeClaim087 : Prop :=
  ∀ {k : ℕ} {B : Finset VolumeII.Covering.S} (h : Cover k B) {r n l : ℕ} (b : LB B (r+1) n) (arith : ∀ u : ℕ, (8-r)*n ≤ (k-r)*u → l ≤ u),
    LB B r l

-- VolumeII.Covering.without
def volumeClaim088 : Prop :=
  ∀ {k : ℕ} {B : Finset VolumeII.Covering.S} (h : Cover k B) {s : S} {x : P} (a : x ∈ out s),
    (∑ y ∈ out (insert x s), degree B (insert y s)) + degree B (insert x s) =
      (k-s.card)*degree B s

-- VolumeII.Covering.degree_pair
def volumeClaim089 : Prop :=
  ∀ {B : Finset VolumeII.Covering.S} (h : Cover 5 B),
    LB B 2 6

-- VolumeII.Covering.pair_cap
def volumeClaim090 : Prop :=
  ∀ {B : Finset VolumeII.Covering.S} (h : Cover 5 B) (s : S) (size : s.card = 2) (x : P) (m : x ∈ out s),
    degree B (insert x s) + 9 ≤ 2*degree B s

-- VolumeII.Covering.seven
def volumeClaim091 : Prop :=
  ∀ {B : Finset VolumeII.Covering.S} (h : Cover 5 B),
    LB B 1 12

-- VolumeII.Covering.empty_lb
def volumeClaim092 : Prop :=
  ∀ {B : Finset VolumeII.Covering.S} {n : ℕ} (h : LB B 0 n),
    n ≤ B.card

-- VolumeII.Covering.five
def volumeClaim093 : Prop :=
  ∀ {B : Finset VolumeII.Covering.S} (h : Cover 5 B),
    20 ≤ B.card

-- VolumeII.Covering.six
def volumeClaim094 : Prop :=
  ∀ {B : Finset VolumeII.Covering.S} (h : Cover 6 B),
    7 ≤ B.card

-- VolumeII.Covering.seven_roster
def volumeClaim095 : Prop :=
  ∀ {B : Finset VolumeII.Covering.S} (h : Cover 7 B),
    5 ≤ B.card

-- VolumeII.Covering.four
def volumeClaim096 : Prop :=
  ∀ {B : Finset VolumeII.Covering.S} (h : Cover 4 B),
    70 ≤ B.card

-- VolumeII.Covering.eight
def volumeClaim097 : Prop :=
  ∀ {B : Finset VolumeII.Covering.S} (h : Cover 8 B),
    1 ≤ B.card

end VolumeII.Covering

-- VolumeII/Critical.lean
namespace VolumeII.Critical
open Dual Decoders
open Cases (Row)

-- VolumeII.Critical.profile16
def volumeClaim098 : Prop :=
  Profile plan16 255 2 failed16

-- VolumeII.Critical.profile17
def volumeClaim099 : Prop :=
  Profile plan17 249 2 failed17

-- VolumeII.Critical.profile18
def volumeClaim100 : Prop :=
  Profile plan18 247 1 failed18

-- VolumeII.Critical.profile19
def volumeClaim101 : Prop :=
  Profile plan19 240 6 failed19

-- VolumeII.Critical.profile20
def volumeClaim102 : Prop :=
  Profile plan20 238 4 failed20

-- VolumeII.Critical.profile21
def volumeClaim103 : Prop :=
  Profile plan21 236 16 failed21

-- VolumeII.Critical.profileControl
def volumeClaim104 : Prop :=
  Profile planControl 263 1 failedControl

end VolumeII.Critical

-- VolumeII/Cuts.lean
namespace VolumeII.Cuts
open Finset

-- VolumeII.Cuts.total
def volumeClaim105 : Prop :=
  ∀ (w : W),
    ∑ i, w.count i = w.length

-- VolumeII.Cuts.full_size
def volumeClaim106 : Prop :=
  ∀ {w : W} (h : Full w),
    8 ≤ w.length

-- VolumeII.Cuts.exactly_once
def volumeClaim107 : Prop :=
  ∀ {w : W} (h : Full w) (l : w.length = 8) (x : L),
    w.count x = 1

-- VolumeII.Cuts.omitted
def volumeClaim108 : Prop :=
  ∀ (v : W) (h : ¬ Full v),
    missed v ∉ v

-- VolumeII.Cuts.interval_test
def volumeClaim109 : Prop :=
  ∀ {w : W} {p : ℕ} (hp : p ≤ 5),
    Safe p w ↔ ∀ vs : List W, vs.flatten = w → vs.length ≤ p → ∃ v ∈ vs, Full v

-- VolumeII.Cuts.split7
def volumeClaim110 : Prop :=
  ∀ (p : ℕ) (w : W) (h : w.length ≤ 7*p),
    ∃ vs : List W, vs.flatten = w ∧ vs.length = p ∧ ∀ v ∈ vs, v.length ≤ 7

-- VolumeII.Cuts.retained
def volumeClaim111 : Prop :=
  ∀ {p : ℕ} {w : W} (h : Safe p w) (hp : p ≤ 5),
    7*p+1 ≤ w.length

-- VolumeII.Cuts.hits
def volumeClaim112 : Prop :=
  ∀ (vs : List W) (i : L),
    (vs.filter (fun v => decide (i ∈ v))).length ≤ vs.flatten.count i

-- VolumeII.Cuts.short_projection
def volumeClaim113 : Prop :=
  ∀ {w : W} (h : Safe 6 w) (l : w.length ≤ 42) (i : L),
    5 ≤ w.count i

-- VolumeII.Cuts.long6
def volumeClaim114 : Prop :=
  ∀ {w : W} (h : Safe 6 w),
    40 ≤ w.length

-- VolumeII.Cuts.tight_three
def volumeClaim115 : Prop :=
  ∀ {w : W} (h : Safe 3 w) (l : w.length = 22) (i : L),
    w.count i ≤ 3

end VolumeII.Cuts

-- VolumeII/Deadline.lean
namespace VolumeII.Deadline
open Finset Parity

-- VolumeII.Deadline.row_budget
def volumeClaim116 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} {s : VolumeII.Parity.Mask} (h : FitsRows w E T s) (d : ℕ) (_hd : 78 ≤ d) (silent : ∀ q, 78 ≤ q → q < d → ∀ j, ¬ reaches w E s q j),
    156+d ≤ T

-- VolumeII.Deadline.passive_lower
def volumeClaim117 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} {s : VolumeII.Parity.Mask} (h : FitsRows w E T s),
    234 ≤ T

-- VolumeII.Deadline.private_outage
def volumeClaim118 : Prop :=
  ∀ {E : VolumeII.Deadline.Wiring} (e : Layout E) (i : Label),
    4 ≤ (witness i).card ∧ ∀ j ∈ witness i, j ∈ E (loc i) → j = i

-- VolumeII.Deadline.two_uses
def volumeClaim119 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} (h : Fixed w E T) (e : Layout E) (i : Label),
    2 ≤ (usable w i).card

-- VolumeII.Deadline.simple
def volumeClaim120 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} (h : Fixed w E T) (e : Layout E) (i : Label) (k : (w i).card ≤ 2) (t : ℕ) (a : t ∈ w i),
    78 ≤ t+(loc i).val

-- VolumeII.Deadline.charge
def volumeClaim121 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} (h : Fixed w E T) (e : Layout E),
    16 ≤ paid w ∧ ∀ i, 2 ≤ (w i).card

end VolumeII.Deadline

-- VolumeII/Decision.lean
namespace VolumeII.Decision
open Finset
open scoped Classical

-- VolumeII.Decision.stopping
def volumeClaim122 : Prop :=
  ∀ {B I Y : Type} (next : B → I → Y → B → Prop) (split : B → I → Prop) (g : B → ℝ) (p : I → ℝ) (b : B) (r : ℝ),
    Within next split g p b r ↔ g b ≤ r ∨ ∃ i, split b i ∧
       ∀ y d, next b i y d → Within next split g p d (r-p i)

-- VolumeII.Decision.bellman_exact
def volumeClaim123 : Prop :=
  ∀ {B I Y : Type} (next : B → I → Y → B → Prop) (split : B → I → Prop) (g : B → ℝ) (p : I → ℝ) (size : B → ℕ) (dec : ∀ b i y d, split b i → next b i y d → size d < size b) (v : B → ℝ) (eqn : ∀ b r, v b ≤ r ↔ g b ≤ r ∨
      ∃ i, split b i ∧ ∀ y d, next b i y d → v d ≤ r-p i) (b : B) (r : ℝ),
    Within next split g p b r ↔ v b ≤ r

-- VolumeII.Decision.closure
def volumeClaim124 : Prop :=
  ∀ {L R : Type} (e : L → R → Prop) (u : L → L → Prop) (v : R → R → Prop) (l : L → Bool) (r : R → Bool),
    Closed e u v l r ↔ ¬ Crosses e u v l r

-- VolumeII.Decision.cut_price
def volumeClaim125 : Prop :=
  ∀ {L R : Type} (e : L → R → Prop) (u : L → L → Prop) (v : R → R → Prop) (finite penalty : (L → Bool) → (R → Bool) → ℝ) (M : ℝ) (pos : ∀ l r, 0 ≤ finite l r) (bound : ∀ l r, finite l r < M) (arc : ∀ l r, Crosses e u v l r → M ≤ penalty l r) (free : ∀ l r, ¬ Crosses e u v l r → penalty l r = 0) (b : ℝ),
    (∃ l r, Closed e u v l r ∧ finite l r ≤ b) ↔
    (∃ l r, finite l r + penalty l r ≤ b)

-- VolumeII.Decision.staffing
def volumeClaim126 : Prop :=
  optimum 3 14 ∧ optimum 4 10 ∧ optimum 5 7 ∧ optimum 6 7 ∧
    (∀ p, 2 < workers p)

-- VolumeII.Decision.protect
def volumeClaim127 : Prop :=
  (∀ a b : Bool, (a && b) = false → (if a then b else a) = false) ∧
    (∀ a b : Bool, (a = false → b = true) → (b = false → a = true) → a = true ∨ b = true) ∧
    (1/4 : ℚ) + 1 = (2:ℚ)*(1-3/8)

end VolumeII.Decision

-- VolumeII/Decode16.lean
namespace VolumeII.Decoders
open Dual Commands
open Cases (Row)

-- VolumeII.Decoders.source16
def volumeClaim128 : Prop :=
  (256, labels plan16) = Cases.fixed[0]!

-- VolumeII.Decoders.pass16
def volumeClaim129 : Prop :=
  stamps (fun s => audit 256 s plan16) rows16 = many

end VolumeII.Decoders

-- VolumeII/Decode17.lean
namespace VolumeII.Decoders
open Dual Commands
open Cases (Row)

-- VolumeII.Decoders.source17
def volumeClaim130 : Prop :=
  (250, labels plan17) = Cases.fixed[1]!

-- VolumeII.Decoders.pass17
def volumeClaim131 : Prop :=
  stamps (fun s => audit 250 s plan17) rows17 = many

end VolumeII.Decoders

-- VolumeII/Decode18.lean
namespace VolumeII.Decoders
open Dual Commands
open Cases (Row)

-- VolumeII.Decoders.source18
def volumeClaim132 : Prop :=
  (248, labels plan18) = Cases.fixed[2]!

-- VolumeII.Decoders.pass18
def volumeClaim133 : Prop :=
  stamps (fun s => audit 248 s plan18) rows18 = many

end VolumeII.Decoders

-- VolumeII/Decode19.lean
namespace VolumeII.Decoders
open Dual Commands
open Cases (Row)

-- VolumeII.Decoders.source19
def volumeClaim134 : Prop :=
  (241, labels plan19) = Cases.fixed[3]!

-- VolumeII.Decoders.pass19
def volumeClaim135 : Prop :=
  stamps (fun s => audit 241 s plan19) rows19 = many

end VolumeII.Decoders

-- VolumeII/Decode20.lean
namespace VolumeII.Decoders
open Dual Commands
open Cases (Row)

-- VolumeII.Decoders.source20
def volumeClaim136 : Prop :=
  (239, labels plan20) = Cases.fixed[4]!

-- VolumeII.Decoders.pass20
def volumeClaim137 : Prop :=
  stamps (fun s => audit 239 s plan20) rows20 = many

end VolumeII.Decoders

-- VolumeII/Decode21.lean
namespace VolumeII.Decoders
open Dual Commands
open Cases (Row)

-- VolumeII.Decoders.source21
def volumeClaim138 : Prop :=
  (237, labels plan21) = Cases.fixed[5]!

-- VolumeII.Decoders.pass21
def volumeClaim139 : Prop :=
  stamps (fun s => audit 237 s plan21) rows21 = many

end VolumeII.Decoders

-- VolumeII/DecodeAnnounced.lean
namespace VolumeII.Decoders
open Dual Commands
open Cases (Row)

-- VolumeII.Decoders.chosenWords
def volumeClaim140 : Prop :=
  choices.map (fun p => (p.1, labels p.2.1)) = Cases.announced

-- VolumeII.Decoders.announcedPass
def volumeClaim141 : Prop :=
  stamps announcedOK choices = four

end VolumeII.Decoders

-- VolumeII/DecodeControl.lean
namespace VolumeII.Decoders
open Dual Commands
open Cases (Row)

-- VolumeII.Decoders.sourceControl
def volumeClaim142 : Prop :=
  labels planControl = Cases.control

-- VolumeII.Decoders.passControl
def volumeClaim143 : Prop :=
  stamps (fun s => audit 264 s planControl) rowsControl = many

end VolumeII.Decoders

-- VolumeII/Disposition.lean
namespace VolumeII.Dual
open Plant Arrival Packed Parity Commands Clock Deadline Finset
open Cases (Row)

-- VolumeII.Dual.fixed
def volumeClaim144 : Prop :=
  ∀ {n b : ℕ} {l : Script} {rs : List (ℕ × Row)} (hn : 78 ≤ n) (time : timed n 0 l) (cost : l.length ≤ b) (pass : stamps (fun s => audit n s l) rs = many),
    FixedBudget b (b+n)

-- VolumeII.Dual.named
def volumeClaim145 : Prop :=
  ∀ {rs : List (ℕ × Script × Row)} (pass : stamps announcedOK rs = four),
    NamedBudget 242

end VolumeII.Dual

-- VolumeII/Drop.lean
namespace VolumeII.Arrival
open Plant Deadline Finset
open scoped Classical

-- VolumeII.Arrival.additive_K
def volumeClaim146 : Prop :=
  ∀ (h : Pattern) (x y : Input) (q : ℕ),
    K h (x+y) q = K h x q + K h y q

-- VolumeII.Arrival.translate_K
def volumeClaim147 : Prop :=
  ∀ (h : Pattern) (v x y : Input) (q : ℕ),
    K h (v+x-y) q = K h v q + K h x q - K h y q

-- VolumeII.Arrival.input_size
def volumeClaim148 : Prop :=
  Fintype.card Input = 3^156

-- VolumeII.Arrival.full_card
def volumeClaim149 : Prop :=
  ∀ {h : VolumeII.Arrival.Pattern} {m : ℕ} (full : lossless h m) (hm : 78 ≤ m),
    Fintype.card (Output h m) = 3^235

-- VolumeII.Arrival.split_inj
def volumeClaim150 : Prop :=
  ∀ {h : VolumeII.Arrival.Pattern} {m : ℕ} (full : lossless h (m+1)) (hm : 78 ≤ m),
    Function.Injective (splitTail h m)

-- VolumeII.Arrival.split_onto
def volumeClaim151 : Prop :=
  ∀ {h : VolumeII.Arrival.Pattern} {m : ℕ} (full : lossless h (m+1)) (hm : 78 ≤ m) (miss : ¬ lossless h m),
    Function.Surjective (splitTail h m)

-- VolumeII.Arrival.drop_card
def volumeClaim152 : Prop :=
  ∀ {h : VolumeII.Arrival.Pattern} {m : ℕ} (full : lossless h (m+1)) (hm : 78 ≤ m) (miss : ¬ lossless h m),
    Fintype.card (Output h m) = 3^234

end VolumeII.Arrival

-- VolumeII/Dual.lean
namespace VolumeII.Dual
open Plant Packed Parity Commands
open Cases (Row add)

-- VolumeII.Dual.wiring
def volumeClaim153 : Prop :=
  ∀ (i : VolumeII.Parity.Label) (j : VolumeII.Plant.J),
    ∀ (i : Label) (j : J),
    block (gate i) j.val = if i ∈ Network.contacts j then (1 <<< 156)-1 else 0

-- VolumeII.Dual.diagonal
def volumeClaim154 : Prop :=
  ∀ (j : VolumeII.Plant.J),
    ∀ j : J, block diag j.val = 1 <<< (2*j.val) ∧
    block (diag <<< 1) j.val = 1 <<< (2*j.val+1)

-- VolumeII.Dual.slice
def volumeClaim155 : Prop :=
  ∀ (a j k : ℕ) (hk : k < 156),
    (block a j).testBit k = a.testBit (156*j+k)

-- VolumeII.Dual.gate_bit
def volumeClaim156 : Prop :=
  ∀ (i : Label) (j : J) {k : ℕ} (hk : k < 156),
    (gate i).testBit (156*j.val+k) = decide (i ∈ Network.contacts j)

-- VolumeII.Dual.diag_bit
def volumeClaim157 : Prop :=
  ∀ (j : J) {k : ℕ} (hk : k < 156),
    Packed.read (diag,0) (156*j.val+k) = (if 2*j.val = k then 1 else 0) ∧
    Packed.read (diag <<< 1,0) (156*j.val+k) = (if 2*j.val+1 = k then 1 else 0)

-- VolumeII.Dual.mixing
def volumeClaim158 : Prop :=
  ∀ (m : ℕ) {a b : Row} (ha : valid a) (hb : valid b),
    valid (mix m a b) ∧ ∀ k, Packed.read (mix m a b) k = if m.testBit k then Packed.read b k else Packed.read a k

-- VolumeII.Dual.scaling
def volumeClaim159 : Prop :=
  ∀ (t : ℕ) {a : Row} (ha : valid a),
    valid (times t a) ∧ ∀ k, Packed.read (times t a) k = (t : T) * Packed.read a k

-- VolumeII.Dual.shifted
def volumeClaim160 : Prop :=
  ∀ {r : Row} (vr : valid r) (t : ℕ),
    valid (r.1 >>> (156*t),r.2 >>> (156*t)) ∧ ∀ j k,
    Packed.read (r.1 >>> (156*t),r.2 >>> (156*t)) (156*j+k) = Packed.read r (156*(t+j)+k)

end VolumeII.Dual

-- VolumeII/Dynamics.lean
namespace VolumeII.Dynamics
open Finset

-- VolumeII.Dynamics.capacity
def volumeClaim161 : Prop :=
  ∀ (a d C : ℝ),
    Bounded a d C ↔ a ≤ C ∧ a ≤ d

-- VolumeII.Dynamics.suffix
def volumeClaim162 : Prop :=
  ∀ (w : List ℝ) (k : ℝ),
    backlog w ≤ k ↔ ∀ a b, w = a++b → a.sum ≤ k

-- VolumeII.Dynamics.serial
def volumeClaim163 : Prop :=
  (8 : ℚ) + max 0 (8-6) = 10 ∧ min (8:ℚ) 10 = 8 ∧ (10:ℚ)-8 = 2 ∧
    (6:ℚ) + max 0 (6-7) = 6 ∧ max (0:ℚ) (2+4-8) = 0

-- VolumeII.Dynamics.stale
def volumeClaim164 : Prop :=
  ∀ {X : Type} [Nontrivial X] (choice : X),
    ∃ alive : Set X, alive.Nonempty ∧ choice ∉ alive

-- VolumeII.Dynamics.traffic
def volumeClaim165 : Prop :=
  ∀ (f g : ℝ),
    f = max (f-g) 0 + min f g ∧ f+g = |f-g| + 2*min f g

-- VolumeII.Dynamics.cocycle
def volumeClaim166 : Prop :=
  ∀ {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z] (π : X → Y) (σ : Y →+ Z) (p : X → X) (q : Y → Y) (r : Z → Z) (x : X),
    gamma (σ ∘ π) p r x = σ (gamma π p q x) + gamma σ q r (π x)

-- VolumeII.Dynamics.cancellation
def volumeClaim167 : Prop :=
  ∀ {I : Type} [Fintype I] (J : I → ℝ),
    (∑ i, max (J i) 0) - max (∑ i, J i) 0 =
      min (∑ i, max (J i) 0) (∑ i, max (-J i) 0)

-- VolumeII.Dynamics.current
def volumeClaim168 : Prop :=
  ∀ {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U] (M : V →+ W) (J : V →+ U),
    Determines M J ↔ ∀ v, M v = 0 → J v = 0

-- VolumeII.Dynamics.first_exit
def volumeClaim169 : Prop :=
  ∀ (p amp I rootRank flux symm first : ℝ) (n : 0 ≤ amp) (b : amp ≤ I) (q : p = amp^2) (cross : flux ≤ rootRank * I^2) (out : first ≤ (p+flux)/2+symm) (prob : first ≤ 1),
    p ≤ I^2 ∧ first ≤ min 1 ((1+rootRank)*I^2/2+symm)

-- VolumeII.Dynamics.product_mass
def volumeClaim170 : Prop :=
  ∀ (weight z : List ℝ) (l : weight.length = z.length),
    (List.zipWith (· * ·) weight z).prod = weight.prod*z.prod

end VolumeII.Dynamics

-- VolumeII/Elimination.lean
namespace VolumeII.Packed
open Cases (Row add)
open Plant Deadline

-- VolumeII.Packed.EqRow.plus
def volumeClaim171 : Prop :=
  ∀ {x y : VolumeII.Deadline.Input} {r s : VolumeII.Cases.Row} (p : EqRow x y r) (q : EqRow x y s),
    EqRow x y (add r s)

-- VolumeII.Packed.EqRow.neg
def volumeClaim172 : Prop :=
  ∀ {x y : VolumeII.Deadline.Input} {r : VolumeII.Cases.Row} (p : EqRow x y r),
    EqRow x y r.swap

-- VolumeII.Packed.sweep_sound
def volumeClaim173 : Prop :=
  ∀ {x y : VolumeII.Deadline.Input} (w : Work) (k : ℕ) (l : holds x y w.1) (d : holds x y w.2),
    holds x y (sweep w k).1 ∧ holds x y (sweep w k).2

-- VolumeII.Packed.fold_sound
def volumeClaim174 : Prop :=
  ∀ {x y : VolumeII.Deadline.Input} (w : Work) (ks : List ℕ) (l : holds x y w.1) (d : holds x y w.2),
    holds x y (ks.foldl sweep w).2

-- VolumeII.Packed.finish_sound
def volumeClaim175 : Prop :=
  ∀ {x y : VolumeII.Deadline.Input} {l : List Row} (h : holds x y l) (ok : finish l),
    x = y

end VolumeII.Packed

-- VolumeII/Equation.lean
namespace VolumeII.Packed
open Plant Deadline Arrival Finset
open Cases (Row add Word)

-- VolumeII.Packed.forms_correct
def volumeClaim176 : Prop :=
  ∀ (h : Pattern) (v : Input) (j : ℕ) (b : j < 78) (t : ℕ),
    means v (form h j t) (homogeneous h v (j:J) t)

-- VolumeII.Packed.line_correct
def volumeClaim177 : Prop :=
  ∀ (h : Pattern) (v : Input) (q d : ℕ) (b : d ≤ 78),
    means v (line h q d) (sumTo (impulse h v) q d)

-- VolumeII.Packed.sound
def volumeClaim178 : Prop :=
  ∀ (h : Pattern) (n : ℕ) (bound : 78 ≤ n) (pass : finish (equations h n)),
    lossless h n

-- VolumeII.Packed.table_eq
def volumeClaim179 : Prop :=
  ∀ (h : Pattern) (n : ℕ),
    table h n (matrix h n) = h

-- VolumeII.Packed.sparse_eq
def volumeClaim180 : Prop :=
  ∀ (w : Word) (s : Parity.Mask) (n : ℕ),
    sparse w s n = matrix (mask (scheduled w) s) n

-- VolumeII.Packed.check_sound
def volumeClaim181 : Prop :=
  ∀ (n : ℕ) (w : Word) (s : Parity.Mask) (b : 78 ≤ n) (ok : check n w s),
    lossless (mask (scheduled w) s) n

end VolumeII.Packed

-- VolumeII/Evidence.lean
namespace VolumeII.Evidence
open Finset

-- VolumeII.Evidence.cuts
def volumeClaim182 : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] (ok : Finset V → Prop) (mono : Monotone ok) (s : Finset V),
    ok s ↔ ∀ f : Finset V, ¬ ok f → (∀ g, f ⊂ g → ok g) → ∃ x ∈ s, x ∉ f

-- VolumeII.Evidence.mark
def volumeClaim183 : Prop :=
  ∀ {V I : Type} {D : I → Finset V} (T : TreeSupports D) (i j : I) (z : V) (a : z ∈ D i) (b : z ∈ D j) (l : T.depth (T.top j) ≤ T.depth (T.top i)),
    T.top i ∈ D j

-- VolumeII.Evidence.pack_pierce
def volumeClaim184 : Prop :=
  ∀ {V I : Type} [DecidableEq V] [DecidableEq I] {D : I → Finset V} (T : TreeSupports D) (s : Finset I),
    ∃ p ⊆ s, Packed D p ∧ ∃ c : Finset V, c.card ≤ p.card ∧ ∀ i ∈ s, ∃ v ∈ c, v ∈ D i

-- VolumeII.Evidence.disjoint_suffices
def volumeClaim185 : Prop :=
  ∀ {V I : Type} {D : I → Finset V} {s p : Finset I} {k : ℕ} (sub : p ⊆ s) (a : Packed D p) (l : k < p.card),
    Survives D s k

-- VolumeII.Evidence.tree_test
def volumeClaim186 : Prop :=
  ∀ {V I : Type} [DecidableEq V] [DecidableEq I] {D : I → Finset V} (T : TreeSupports D) (s : Finset I) (k : ℕ),
    Survives D s k ↔ ∃ p ⊆ s, Packed D p ∧ k < p.card

-- VolumeII.Evidence.exception_union
def volumeClaim187 : Prop :=
  ∀ {V I : Type} [DecidableEq I] (js : Finset (Finset V)) (p : Finset V → Finset I) (k : ℕ) (size : ∀ j ∈ js, (p j).card ≤ k-j.card+1),
    (js.biUnion p).card ≤ ∑ j ∈ js, (k-j.card+1)

-- VolumeII.Evidence.gap_mean
def volumeClaim188 : Prop :=
  ∀ (k n : ℕ) (h : k ≤ n) (e : ℝ) (balance : ((n:ℝ)-k+1)*e = k),
    e+1 = (n+1 : ℝ)/(n-k+1)

end VolumeII.Evidence

-- VolumeII/Execution.lean
namespace VolumeII.Network
open Plant Cuts Finset

-- VolumeII.Network.outside
def volumeClaim189 : Prop :=
  ∀ (w : Cuts.Plan) (i : L) (r : Fin 3),
    i ∈ omitPhase r w ↔ ∃ a ∈ w, a.1 ≠ r ∧ a.2 = i

-- VolumeII.Network.obscured
def volumeClaim190 : Prop :=
  ∀ (z : ℕ) (w : Cuts.Plan),
    Defeat z w ↔ ∃ h, allowed z w h ∧ Blind (execute h)

-- VolumeII.Network.recovery
def volumeClaim191 : Prop :=
  ∀ (u : Schedule),
    separates u ↔ ¬Blind u

-- VolumeII.Network.scheduler
def volumeClaim192 : Prop :=
  ∀ (z : ℕ) (w : Cuts.Plan),
    robust z w ↔ ∀ h, allowed z w h → separates (execute h)

-- VolumeII.Network.end_to_end_motion
def volumeClaim193 : Prop :=
  ∀ (z : ℕ) (hz : z ≤ 5),
    IsLeast {n | ∃ w : Cuts.Plan, w.length = n ∧
      ∀ h, allowed z w h → separates (execute h)} (price z)

end VolumeII.Network

-- VolumeII/Feedback.lean
namespace VolumeII.Feedback

-- VolumeII.Feedback.corollary18_3
def volumeClaim194 : Prop :=
  ∀ {X Y H W : Type} [AddCommGroup X] [AddCommGroup Y] [Nonempty H] (obs : H → W → X →+ Y) (budget : W → Prop),
    Adaptive obs budget ↔ ∃ w, budget w ∧ ∀ h, Function.Injective (obs h w)

-- VolumeII.Feedback.triangular
def volumeClaim195 : Prop :=
  ∀ {A B C D : Type} [Nonempty C] (first : A → B ≃ C) (rest : A → D),
    Function.Injective (fun p : A × B => (first p.1 p.2,rest p.1)) ↔
      Function.Injective rest

-- VolumeII.Feedback.counted
def volumeClaim196 : Prop :=
  ∀ {A B C D : Type} [Fintype C] [Fintype D] (first : A → B ≃ C) (rest : A → D) [Fintype ↥(Set.range rest)] [Fintype ↥(Set.range (fun p : A × B => (first p.1 p.2,rest p.1)))],
    Fintype.card ↥(Set.range (fun p : A × B => (first p.1 p.2,rest p.1))) =
    Fintype.card C * Fintype.card ↥(Set.range rest)

-- VolumeII.Feedback.visits
def volumeClaim197 : Prop :=
  ∀ {X : Type} [AddCommGroup X] {n : ℕ} (a b : ℕ → X) (h : 0 < n),
    (∀ q, a q = b q) ↔ (∀ q < n, a q = b q) ∧
      ∀ q, n ≤ q → a q - a (q-n) = b q - b (q-n)

end VolumeII.Feedback

-- VolumeII/Forest.lean
namespace VolumeII.Forest
open Finset

-- VolumeII.Forest.includes
def volumeClaim198 : Prop :=
  ∀ (b : Bool) (e x : ℚ) (j : ℕ) (a z : Bool → ℕ → Option ℚ),
    x ∈ combine b e j a z ↔ ∃ k ≤ j, ∃ c u v, a b (j-k) = some u ∧ z c k = some v ∧
      x = u+v+link b c e

-- VolumeII.Forest.exact_entry
def volumeClaim199 : Prop :=
  ∀ (t : Layout) (b : Bool) (j : ℕ),
    (∀ x, best t b j = some x → feasible t b j x) ∧
    ∀ x, feasible t b j x → ∃ y, best t b j = some y ∧ x ≤ y

-- VolumeII.Forest.maximum
def volumeClaim200 : Prop :=
  ∀ (t : Layout) (b : Bool) (j : ℕ) (x : ℚ),
    best t b j = some x ↔ IsGreatest {y | feasible t b j y} x

-- VolumeII.Forest.work
def volumeClaim201 : Prop :=
  ∀ (K : ℕ) (t : Layout),
    slots K t + 4*(K+1)^2 ≤ vertices t * (2*(K+1)+4*(K+1)^2)

end VolumeII.Forest

-- VolumeII/GSPNine.lean
namespace GSP.Nine
open Finset GSP.Schedules

-- GSP.Nine.test
def volumeClaim202 : Prop :=
  ∀ (r : ℕ) (hr : 0 < r) (U : Menu),
    covers row r U ↔ ok r U

-- GSP.Nine.robust_iff
def volumeClaim203 : Prop :=
  ∀ (r : ℕ) (hr : 0 < r) (U : Menu) (P : Plan),
    robust row r 2 U P ↔ ∀ t : Phase, ok r (left U P t)

-- GSP.Nine.count
def volumeClaim204 : Prop :=
  ∀ (U : Menu) (P : Plan) (t : Phase),
    (left U P t).card = ∑ i ∈ U, score (P i) t

-- GSP.Nine.score_le
def volumeClaim205 : Prop :=
  ∀ (p : Finset Phase),
    score p 0 + score p 1 + score p 2 ≤ 1+p.card ∧
    score p 0 + score p 1 + score p 2 ≤ 2*p.card

-- GSP.Nine.cost_lower
def volumeClaim206 : Prop :=
  ∀ (r : ℕ) (hr : 0 < r) (U : Menu) (P : Plan) (hp : robust row r 2 U P),
    floorCost r U.card ≤ cost U P

-- GSP.Nine.five_forced
def volumeClaim207 : Prop :=
  ∀ (U : Menu) (P : Plan) (hp : robust row 5 2 U P),
    16 ≤ cost U P

-- GSP.Nine.lower
def volumeClaim208 : Prop :=
  ∀ (r K b : ℕ) (hr : 0 < r) (hw : FixedWorks r K b),
    fixed r K ≤ b

end GSP.Nine

-- VolumeII/GSPSchedules.lean
namespace GSP.Schedules
open Finset

-- GSP.Schedules.avoids
def volumeClaim209 : Prop :=
  ∀ {I T : Type} [DecidableEq I] [DecidableEq T] (R : Finset I → Prop) (r d : ℕ) (U : Finset I) (P : I → Finset T),
    robust R r d U P ↔ ∀ Q : Finset T, Q.card < d → covers R r (survives U P Q)

-- GSP.Schedules.covers_more
def volumeClaim210 : Prop :=
  ∀ {I : Type} [DecidableEq I] (R : Finset I → Prop) (r : ℕ) {U V : Finset I} (uv : U ⊆ V) (h : covers R r U),
    covers R r V

-- GSP.Schedules.install
def volumeClaim211 : Prop :=
  ∀ {I T : Type} [DecidableEq I] [DecidableEq T] (R : Finset I → Prop) (r d : ℕ) (U : Finset I) (P : I → Finset T) (hd : 0 < d) (h : robust R r d U P),
    covers R r U

-- GSP.Schedules.all_phases
def volumeClaim212 : Prop :=
  ∀ {I T : Type} [DecidableEq I] [DecidableEq T] (R : Finset I → Prop) (r d : ℕ) (U : Finset I) (D : Finset T) (hc : covers R r U) (hD : d ≤ D.card),
    robust R r d U (fun _ => D)

-- GSP.Schedules.install_iff
def volumeClaim213 : Prop :=
  ∀ {I T : Type} [DecidableEq I] [DecidableEq T] (R : Finset I → Prop) (r d : ℕ) (U : Finset I) (hd : 0 < d) (D : Finset T) (hD : D.card = d),
    covers R r U ↔ ∃ P : I → Finset T, robust R r d U P ∧ cost U P = U.card*d

-- GSP.Schedules.essential
def volumeClaim214 : Prop :=
  ∀ {I T : Type} [DecidableEq I] [DecidableEq T] (R : Finset I → Prop) (r d : ℕ) (U : Finset I) (P : I → Finset T) {K : ℕ} (hk : forces R r K) (hU : U.card ≤ K) (h : robust R r d U P) (i : I) (hi : i ∈ U),
    d ≤ (P i).card

-- GSP.Schedules.multiply
def volumeClaim215 : Prop :=
  ∀ {I T : Type} [DecidableEq I] [DecidableEq T] (R : Finset I → Prop) (r d : ℕ) (U : Finset I) (P : I → Finset T) {K : ℕ} (hd : 0 < d) (hk : forces R r K) (hU : U.card ≤ K) (h : robust R r d U P),
    K*d ≤ cost U P

-- GSP.Schedules.same_proofs
def volumeClaim216 : Prop :=
  ∀ {I T : Type} [DecidableEq I] [DecidableEq T] (R : Finset I → Prop) (r d : ℕ) (K : ℕ) (hd : 0 < d) (D : Finset T) (hD : D.card = d),
    forces R r K ↔ ∀ V, V.card ≤ K → ∀ p : I → Finset T,
        robust R r d V p → K*d ≤ cost V p

-- GSP.Schedules.row_witness
def volumeClaim217 : Prop :=
  ∀ {I : Type} [DecidableEq I] (r : ℕ) (U : Finset I) (E : Finset I),
    r ≤ (E ∩ U).card ↔ ∀ F : Finset I, F ⊆ U → F.card < r →
        (E ∩ (U \ F)).Nonempty

-- GSP.Schedules.avoid_exact
def volumeClaim218 : Prop :=
  ∀ {I T : Type} [DecidableEq I] [DecidableEq T] (R : Finset I → Prop) (r d : ℕ) (U : Finset I) (P : I → Finset T) [Fintype T] (hd : 0 < d) (hd' : d ≤ Fintype.card T),
    robust R r d U P ↔ ∀ Q : Finset T, Q.card = d-1 → covers R r (survives U P Q)

end GSP.Schedules

-- VolumeII/History.lean
namespace VolumeII.History
open Finset

-- VolumeII.History.survivor
def volumeClaim219 : Prop :=
  ∀ {X : Type} [Fintype X] (p : X → ℝ) (K : ℕ → X → X → ℝ) (P : X → Bool) (n : ℕ) (y : X),
    live p K P n y = ∑ h, if alive P n y h then weight p K n y h else 0

-- VolumeII.History.conservation
def volumeClaim220 : Prop :=
  ∀ {X : Type} [Fintype X] (p : X → ℝ) (K : ℕ → X → X → ℝ) (a : ∑ x, p x = 1) (k : ∀ i x, ∑ y, K i x y = 1) (n : ℕ),
    ∑ y, ∑ h, weight p K n y h = 1

-- VolumeII.History.exit_mass
def volumeClaim221 : Prop :=
  ∀ {X : Type} [Fintype X] (p : X → ℝ) (K : ℕ → X → X → ℝ) (P : X → Bool) (a : ∑ x, p x = 1) (k : ∀ i x, ∑ y, K i x y = 1) (n : ℕ),
    (∑ y, ∑ h, if alive P n y h then 0 else weight p K n y h) =
      1 - ∑ y, live p K P n y

-- VolumeII.History.first_le_count
def volumeClaim222 : Prop :=
  ∀ {H : Type} [Fintype H] (prob : H → ℝ) (n : H → ℕ) (pos : ∀ h, 0 ≤ prob h),
    (∑ h, if 0 < n h then prob h else 0) ≤ ∑ h, prob h * n h

-- VolumeII.History.normalizers
def volumeClaim223 : Prop :=
  ∀ {H : Type} [Fintype H] (a z : H → List ℝ) (len : ∀ h, (a h).length = (z h).length),
    (∑ h, (List.zipWith (· * ·) (a h) (z h)).prod) = ∑ h, (a h).prod * (z h).prod

-- VolumeII.History.bounded_partition
def volumeClaim224 : Prop :=
  ∀ {H : Type} [Fintype H] (a f : H → ℝ) (B C : ℝ) (bound : ∑ h, |a h| ≤ B) (pos : 0 ≤ C) (norm : ∀ h, |f h| ≤ C),
    |∑ h, a h * f h| ≤ B*C

end VolumeII.History

-- VolumeII/Interface.lean
namespace VolumeII.Interface
open Relation

-- VolumeII.Interface.append
def volumeClaim225 : Prop :=
  ∀ {X A : Type} (s : A → X → X) (a : X) (w : List A) (t : A),
    Control.run s id a (w ++ [t]) = s t (Control.run s id a w)

-- VolumeII.Interface.quotient
def volumeClaim226 : Prop :=
  ∀ {X A : Type} (s : A → X → X) (r : X → X → Prop),
    IsLeast {p : X → X → Prop | Equivalence p ∧ r ≤ p ∧
       ∀ t x y, p x y → p (s t x) (s t y)} (EqvGen (Propagated s r))

-- VolumeII.Interface.minimax
def volumeClaim227 : Prop :=
  ∀ {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : E → Y) (target : E → ℝ) (u : E) (ρ : ℝ) (hρ : 0 ≤ ρ) (kernel : ∀ t : ℝ, D (t • u) = D 0) (residual : Determines D (fun x => target x - inner ℝ u x)),
    IsLeast {r : ℝ | ∃ f : Y → ℝ, ∀ x : E, ‖x‖ ≤ ρ → |target x - f (D x)| ≤ r} (ρ * ‖u‖)

end VolumeII.Interface

-- VolumeII/Interrogation.lean
namespace VolumeII.Bench
open Finset Questions

-- VolumeII.Bench.rivals
def volumeClaim228 : Prop :=
  ∀ {I X : Type} {ans : I → X → Bool} {d : ℕ} {s : Finset X} (tree : Tree ans d s) (x : X) (hx : x ∈ s) (F : Finset X) (sub : F ⊆ s) (away : x ∉ F) (one : ∀ i, (F.filter fun y => ans i y ≠ ans i x).card ≤ 1),
    F.card ≤ d

-- VolumeII.Bench.strategy
def volumeClaim229 : Prop :=
  ∀ {w d : ℕ} {s : Finset ℕ} (p : Plan) (h : legal w p d) (ok : ∀ x ∈ s, recognizes p x = true),
    Tree (bit w) d s ∧ s.card ≤ leaves p

end VolumeII.Bench

-- VolumeII/Inverse.lean
namespace VolumeII.Dual
open Plant Arrival Packed Parity Commands Clock Deadline Finset
open Cases (Row)

-- VolumeII.Dual.bounds
def volumeClaim230 : Prop :=
  ∀ {r : VolumeII.Cases.Row} {s n : ℕ} {l : VolumeII.Commands.Script} (ok : audit n s l r),
    valid r ∧ (∀ k < 156, ∀ q, q ∉ Ico 78 n → weight r k q = 0) ∧
    pull r s 0 l = ((diag,0),(diag <<< 1,0))

-- VolumeII.Dual.transpose
def volumeClaim231 : Prop :=
  ∀ {n : ℕ} (h : Pattern) (v : Input) (w : ℕ → T) (support : ∀ q, q ∉ Ico 78 n → w q = 0),
    (∑ q ∈ Ico 78 n, w q * K h v q) =
    ∑ j ∈ range 78, ∑ t ∈ Ico 0 n, w (t+j) * impulse h v t (j:J)

-- VolumeII.Dual.left_inverse
def volumeClaim232 : Prop :=
  ∀ {r : VolumeII.Cases.Row} {s n k : ℕ} {l : VolumeII.Commands.Script} (f : timed n 0 l) (ok : audit n s l r) (v : Input) (hk : k < 156),
    decode n r k (K (mask (Commands.normalize l) (survivors s)) v) =
    ∑ j ∈ range 78,
     ((if 2*j=k then (1:T) else 0)*(v (j:J)).1 +
      (if 2*j+1=k then (1:T) else 0)*(v (j:J)).2)

-- VolumeII.Dual.recover
def volumeClaim233 : Prop :=
  ∀ {r : VolumeII.Cases.Row} {s n : ℕ} {l : VolumeII.Commands.Script} (f : timed n 0 l) (ok : audit n s l r) (v : Input) (j : J),
    let x := K (mask (Commands.normalize l) (survivors s)) v
    (decode n r (2*j.val) x, decode n r (2*j.val+1) x) = v j

-- VolumeII.Dual.sound
def volumeClaim234 : Prop :=
  ∀ {r : VolumeII.Cases.Row} {s n : ℕ} {l : VolumeII.Commands.Script} (hn : 78 ≤ n) (f : timed n 0 l) (ok : audit n s l r),
    lossless (mask (Commands.normalize l) (survivors s)) n

end VolumeII.Dual

-- VolumeII/LastTick.lean
namespace VolumeII.Dual
open Arrival Packed Commands Clock
open Cases (Row)

-- VolumeII.Dual.shorten
def volumeClaim235 : Prop :=
  ∀ {n s : ℕ} {l : Script} {r : Row} (p : (r.1 ||| r.2) >>> (156*n) = 0) (ok : audit (n+1) s l r = true),
    audit n s l r = true

-- VolumeII.Dual.exact_profile
def volumeClaim236 : Prop :=
  ∀ {m count : ℕ} {l : Script} {rs cs : List (ℕ × Row)} (t : 234 ≤ m ∧ m < 390 ∧ timed m 0 l = true ∧ timed (m+1) 0 l = true ∧
      timed 390 0 l = true) (pass : stamps (fun s => audit (m+1) s l) rs = many) (size : (cs.map Prod.fst).toFinset.card = count) (live : ∀ s ∈ (cs.map Prod.fst), s < 256 ∧ 4 ≤ (survivors s).card) (fail : missing m l cs = true) (succ : shortens m rs cs = true),
    Profile l m count cs

end VolumeII.Dual

-- VolumeII/Law0.lean
namespace VolumeII.ExactRisk
open Supply

-- VolumeII.ExactRisk.version0
def volumeClaim237 : Prop :=
  masks.map (variance 0) = reference0

end VolumeII.ExactRisk

-- VolumeII/Law1.lean
namespace VolumeII.ExactRisk
open Supply

-- VolumeII.ExactRisk.version1
def volumeClaim238 : Prop :=
  masks.map (variance 1) = reference1

end VolumeII.ExactRisk

-- VolumeII/Law2.lean
namespace VolumeII.ExactRisk
open Supply

-- VolumeII.ExactRisk.version2
def volumeClaim239 : Prop :=
  masks.map (variance 2) = reference2

end VolumeII.ExactRisk

-- VolumeII/Law3.lean
namespace VolumeII.ExactRisk
open Supply

-- VolumeII.ExactRisk.version3
def volumeClaim240 : Prop :=
  masks.map (variance 3) = reference3

end VolumeII.ExactRisk

-- VolumeII/Learning.lean
namespace VolumeII.Bench

-- VolumeII.Bench.one_label
def volumeClaim241 : Prop :=
  Metrics 1 2 1 1

-- VolumeII.Bench.two_labels
def volumeClaim242 : Prop :=
  Metrics 2 5 3 3

-- VolumeII.Bench.three_labels
def volumeClaim243 : Prop :=
  Metrics 3 36 8 6

-- VolumeII.Bench.four_labels
def volumeClaim244 : Prop :=
  Metrics 4 989 20 13

end VolumeII.Bench

-- VolumeII/Memory.lean
namespace VolumeII.Plant
open Finset
open scoped Classical

-- VolumeII.Plant.local_card
def volumeClaim245 : Prop :=
  ∀ (t : T) (R : Finset T),
    Fintype.card (Local t R) = 3 ^ min 2 R.card

-- VolumeII.Plant.memory_count
def volumeClaim246 : Prop :=
  ∀ (t : T) (P : Profile),
    Fintype.card (Mem t P) = 3 ^ dim P

-- VolumeII.Plant.onto
def volumeClaim247 : Prop :=
  ∀ (t : T) (P : Profile),
    Function.Surjective (code t P)

-- VolumeII.Plant.kernel
def volumeClaim248 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {P : VolumeII.Plant.Profile} (hp : Realizes m P) (t : T) (z w : State),
    code t P z = code t P w ↔ Same m t z w

-- VolumeII.Plant.capacity
def volumeClaim249 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {P : VolumeII.Plant.Profile} (hp : Realizes m P) (n : ℕ),
    Fits m n ↔ dim P ≤ n

-- VolumeII.Plant.updates
def volumeClaim250 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {P : VolumeII.Plant.Profile} (hp : Realizes m P) (t : T),
    (∃ u : Mem t P → Mem (t+1) P, ∀ z, u (code t P z) = code (t+1) P (tick z)) ∧
    (∀ i, ∃ u : Mem t P → Mem t P, ∀ z, u (code t P z) = code t P (call (m t i) z))

-- VolumeII.Plant.theorem24_1
def volumeClaim251 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} (b : J) (R : Finset T) (hp : Realizes m (repair b R)) (n : ℕ),
    Fits m n ↔ 233 + min 2 R.card ≤ n

-- VolumeII.Plant.old_menu
def volumeClaim252 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} (H : Finset J) (hp : Realizes m (fun j => if j ∈ H then univ else ∅)) (n : ℕ),
    Fits m n ↔ 79 + 2 * H.card ≤ n

end VolumeII.Plant

-- VolumeII/Modes.lean
namespace VolumeII.Modes
open Finset

-- VolumeII.Modes.factor
def volumeClaim253 : Prop :=
  ∀ {G I A F : Type} [Field F] (group : I → G) (sign : G → A → F) (W : Set (I → F)) (cl : SpanClosed W) (stable : ∀ x ∈ W, ∀ a, scaled group sign a x ∈ W) (x : I → F) (hx : x ∈ W) (a : A) (c d : F),
    (fun i => ((sign (group i) a - c)/d) * x i) ∈ W

-- VolumeII.Modes.projector
def volumeClaim254 : Prop :=
  ∀ {G I A F : Type} [DecidableEq G] [Fintype G] [Field F] (group : I → G) (sign : G → A → F) (separate : Function.Injective sign) (W : Set (I → F)) (cl : SpanClosed W) (stable : ∀ x ∈ W, ∀ a, scaled group sign a x ∈ W) (x : I → F) (hx : x ∈ W) (g : G),
    piece group g x ∈ W

-- VolumeII.Modes.sum_pieces
def volumeClaim255 : Prop :=
  ∀ {G I F : Type} [DecidableEq G] [Fintype G] [Field F] (group : I → G) (x : I → F) (i : I),
    ∑ g, piece group g x i = x i

-- VolumeII.Modes.modes_iff
def volumeClaim256 : Prop :=
  ∀ {G I A F : Type} [DecidableEq G] [Fintype G] [Field F] (group : I → G) (sign : G → A → F) (separate : Function.Injective sign) (W : Set (I → F)) (cl : SpanClosed W),
    (∀ x ∈ W, ∀ a, scaled group sign a x ∈ W) ↔ ∀ x ∈ W, ∀ g, piece group g x ∈ W

-- VolumeII.Modes.menu_size
def volumeClaim257 : Prop :=
  ∀ {G A : Type} [Fintype G] {U : Type} [Fintype A] [Fintype U],
    (∃ code : G → A → U, Function.Injective code) ↔
      Fintype.card G ≤ (Fintype.card U) ^ Fintype.card A

end VolumeII.Modes

-- VolumeII/Motion.lean
namespace VolumeII.Cuts
open Finset

-- VolumeII.Cuts.lengths
def volumeClaim258 : Prop :=
  ∀ (w : Plan),
    (omitPhase 0 w).length + (omitPhase 1 w).length + (omitPhase 2 w).length = 2*w.length

-- VolumeII.Cuts.counts
def volumeClaim259 : Prop :=
  ∀ (w : Plan) (i : L),
    (omitPhase 0 w).count i + (omitPhase 1 w).count i + (omitPhase 2 w).count i =
    2 * (labels w).count i

-- VolumeII.Cuts.basic
def volumeClaim260 : Prop :=
  ∀ {z : ℕ} {w : Plan} (hz : z ≤ 4) (h : robust z w),
    3*(8+7*z) ≤ 2*w.length

-- VolumeII.Cuts.lower_by_label
def volumeClaim261 : Prop :=
  ∀ (w : Plan) (n : ℕ) (h : ∀ i, n ≤ (labels w).count i),
    8*n ≤ w.length

-- VolumeII.Cuts.stationary
def volumeClaim262 : Prop :=
  ∀ {w : Plan} (h : robust 0 w),
    16 ≤ w.length

-- VolumeII.Cuts.two_changes
def volumeClaim263 : Prop :=
  ∀ {w : Plan} (h : robust 2 w),
    34 ≤ w.length

-- VolumeII.Cuts.five_changes
def volumeClaim264 : Prop :=
  ∀ {w : Plan} (h : robust 5 w),
    62 ≤ w.length

-- VolumeII.Cuts.theorem20_lower
def volumeClaim265 : Prop :=
  ∀ (z : ℕ) (hz : z ≤ 5) (w : Plan) (h : robust z w),
    price z ≤ w.length

end VolumeII.Cuts

-- VolumeII/MotionData.lean
namespace VolumeII.Cases

-- VolumeII.Cases.moving_witnesses
def volumeClaim266 : Prop :=
  changes = true

end VolumeII.Cases

-- VolumeII/Notice.lean
namespace VolumeII.Covering
open Finset

-- VolumeII.Covering.private_test
def volumeClaim267 : Prop :=
  ∀ (s : S) (h : s.card = 4) (w : Plan) (win : good w s),
    s ⊆ roster w

-- VolumeII.Covering.roster_bound
def volumeClaim268 : Prop :=
  ∀ (w : Plan),
    2*(roster w).card ≤ cost w

-- VolumeII.Covering.two_rounds
def volumeClaim269 : Prop :=
  ∀ (b s : S) (n : s.card = 4) (inc : s ⊆ b) (live : S) (d : s ⊆ live),
    good (rounds b) live

-- VolumeII.Covering.message_iff
def volumeClaim270 : Prop :=
  ∀ (k b m : ℕ) (hi : k ≤ 8) (l : 2*k ≤ b) (u : b ≤ 2*k+1),
    Protocol m b ↔ ∃ B, Cover k B ∧ B.card ≤ m

-- VolumeII.Covering.build
def volumeClaim271 : Prop :=
  ∀ (k : ℕ) (a : 4 ≤ k) (d : k ≤ 8),
    feasible k (family k)

-- VolumeII.Covering.theorem19_1
def volumeClaim272 : Prop :=
  ∀ (k b m : ℕ) (a : 4 ≤ k) (d : k ≤ 8) (l : 2*k ≤ b) (u : b ≤ 2*k+1),
    Protocol m b ↔ messages k ≤ m

end VolumeII.Covering

-- VolumeII/Observation.lean
namespace VolumeII.Dual
open Plant Arrival Packed Commands Clock Deadline Finset
open Cases (Row)

-- VolumeII.Dual.window
def volumeClaim273 : Prop :=
  ∀ (b : Bool),
    ∀ b : Bool, (selector b).1 >>> (156*390) = 0 ∧
    ∀ i : Fin 390, block (selector b).1 i.val =
      if start b ≤ i.val ∧ i.val < start b+156 then 1 <<< (i.val-start b) else 0

-- VolumeII.Dual.weight_eq
def volumeClaim274 : Prop :=
  ∀ (b : Bool) {k : ℕ} (hk : k < 156) (q : ℕ),
    weight (selector b) k q = if start b+k = q then 1 else 0

-- VolumeII.Dual.fetch
def volumeClaim275 : Prop :=
  ∀ (s : ℕ) {l : Script} (f : timed 390 0 l) (z : Row) (b : Bool) {k : ℕ} (hk : k < 156),
    Packed.read (sample s l (selector b) z) k = K (history s l) (seed z) (start b+k)

-- VolumeII.Dual.clip_read
def volumeClaim276 : Prop :=
  ∀ {k d : ℕ} (a : Row) (h : k < d),
    Packed.read (clip d a) k = Packed.read a k

-- VolumeII.Dual.late_eq
def volumeClaim277 : Prop :=
  ∀ {m s : ℕ} {l : Script} {z : Row} (lo : 234 ≤ m) (hi : m < 390) (f : timed 390 0 l) (t : late m s l z) (q : ℕ) (low : 78 ≤ q) (high : q ≤ m),
    K (history s l) (seed z) q = if m=q then 1 else 0

-- VolumeII.Dual.null_K
def volumeClaim278 : Prop :=
  ∀ (h : Pattern) (q : ℕ),
    K h (0:Input) q = 0

-- VolumeII.Dual.witness
def volumeClaim279 : Prop :=
  ∀ {m s : ℕ} {l : Script} {z : Row} (lo : 234 ≤ m) (hi : m < 390) (f : timed 390 0 l) (t : late m s l z),
    ¬ lossless (history s l) m

end VolumeII.Dual

-- VolumeII/Obstruction.lean
namespace VolumeII.Deadline
open Finset Parity

-- VolumeII.Deadline.vanish
def volumeClaim280 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} {s : VolumeII.Parity.Mask} (h : Fixed w E T) (e : Layout E) (z : Normal w s) (q : ℕ) (_d : q ≤ 79) (j : Branch) (b : q < 77+j.val),
    ¬ reaches w E s q j

-- VolumeII.Deadline.row78
def volumeClaim281 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} {s : VolumeII.Parity.Mask} (h : Fixed w E T) (e : Layout E) (z : Normal w s) (a : ∑ i ∈ s, coeff w A 78 i = 0) (b : ∑ i ∈ s, coeff w B 77 i = 0) (j : Branch),
    ¬ reaches w E s 78 j

-- VolumeII.Deadline.row79
def volumeClaim282 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} {s : VolumeII.Parity.Mask} (h : Fixed w E T) (e : Layout E) (z : Normal w s) (a : ∑ i ∈ s, coeff w A 79 i = 0) (b : ∑ i ∈ s, coeff w B 78 i = 0) (c : ∑ i ∈ s, coeff w B 77 i = 0) (j : Branch),
    ¬ reaches w E s 79 j

-- VolumeII.Deadline.simple_all
def volumeClaim283 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} (h : Fixed w E T) (e : Layout E) (m : paid w = 16),
    ∀ s, Normal w s

-- VolumeII.Deadline.one_exception
def volumeClaim284 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} (h : Fixed w E T) (e : Layout E) (m : paid w = 17),
    ∃ x : Label, ∀ s, x ∉ s → Normal w s

-- VolumeII.Deadline.theorem18_2_lower
def volumeClaim285 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} (h : Fixed w E T) (e : Layout E),
    16 ≤ paid w ∧ 252 ≤ paid w + T

-- VolumeII.Deadline.actual_charge
def volumeClaim286 : Prop :=
  ∀ {w : VolumeII.Deadline.Plan} {E : VolumeII.Deadline.Wiring} {T : ℕ} (h : Fixed w E T) (e : Layout E) (calls : ℕ) (b : paid w ≤ calls),
    16 ≤ calls ∧ 252 ≤ calls+T

end VolumeII.Deadline

-- VolumeII/Optimal.lean
namespace VolumeII.Cuts

-- VolumeII.Cuts.every_five
def volumeClaim287 : Prop :=
  ∀ (F : Finset VolumeII.Cuts.L),
    ∀ F : Finset L, F.card = 5 → 6 ≤ scan F ∅ shortWord

-- VolumeII.Cuts.schedules_5
def volumeClaim288 : Prop :=
  robust 5 (examplePlan 5)

-- VolumeII.Cuts.theorem20_1
def volumeClaim289 : Prop :=
  ∀ (z : ℕ) (hz : z ≤ 5),
    (∃ w : Plan, robust z w ∧ w.length = price z) ∧
    (∀ w : Plan, robust z w → price z ≤ w.length)

end VolumeII.Cuts

-- VolumeII/Outage.lean
namespace VolumeII.Cuts
open Finset

-- VolumeII.Cuts.suppress_iff
def volumeClaim290 : Prop :=
  ∀ (F : Finset L) (k : F.card = 5) (v : W),
    Suppress F v ↔ ¬ ∀ i ∈ F, i ∈ v

-- VolumeII.Cuts.erase_append
def volumeClaim291 : Prop :=
  ∀ (a : Fin 3) (v w : Plan),
    omitPhase a (v++w) = omitPhase a v ++ omitPhase a w

-- VolumeII.Cuts.erase_flat
def volumeClaim292 : Prop :=
  ∀ (a : Fin 3) (vs : List Plan),
    (vs.map (omitPhase a)).flatten = omitPhase a vs.flatten

-- VolumeII.Cuts.lift_cut
def volumeClaim293 : Prop :=
  ∀ (a : Fin 3) (w : Plan) (u v : W) (h : omitPhase a w = u++v),
    ∃ x y, w = x++y ∧ omitPhase a x = u ∧ omitPhase a y = v

-- VolumeII.Cuts.lift_partition
def volumeClaim294 : Prop :=
  ∀ (a : Fin 3) (w : Plan) (vs : List W) (h : vs.flatten = omitPhase a w) (ne : vs ≠ []),
    ∃ xs : List Plan, xs.flatten = w ∧ xs.map (omitPhase a) = vs

-- VolumeII.Cuts.adversary
def volumeClaim295 : Prop :=
  ∀ (z : ℕ) (w : Plan),
    robust z w ↔ ¬ Defeat z w

-- VolumeII.Cuts.exact_motion
def volumeClaim296 : Prop :=
  ∀ (z : ℕ) (hz : z ≤ 5),
    IsLeast {n | ∃ w : Plan, w.length = n ∧ ¬Defeat z w} (price z)

end VolumeII.Cuts

-- VolumeII/Packed.lean
namespace VolumeII.Packed
open Plant Deadline Finset
open Cases (Row add)

-- VolumeII.Packed.lanes
def volumeClaim297 : Prop :=
  ∀ (a b c d : Bool) (h : (a && b) = false) (g : (c && d) = false),
    let x := ((a ^^ (a && (c || d))) || (c ^^ (c && (a || b)))) || (b && d)
    let y := ((b ^^ (b && (c || d))) || (d ^^ (d && (a || b)))) || (a && c)
    (x && y) = false ∧ lane x y = lane a b + lane c d

-- VolumeII.Packed.plus
def volumeClaim298 : Prop :=
  ∀ {r s : Row} (v : valid r) (w : valid s),
    valid (add r s) ∧ ∀ k, read (add r s) k = read r k + read s k

-- VolumeII.Packed.negate
def volumeClaim299 : Prop :=
  ∀ {r : Row} (v : valid r),
    valid r.swap ∧ ∀ k, read r.swap k = -read r k

-- VolumeII.Packed.means.plus
def volumeClaim300 : Prop :=
  ∀ {x : VolumeII.Deadline.Input} {r s : VolumeII.Cases.Row} {a b : VolumeII.Plant.T} (p : means x r a) (q : means x s b),
    means x (add r s) (a+b)

-- VolumeII.Packed.means.neg
def volumeClaim301 : Prop :=
  ∀ {x : VolumeII.Deadline.Input} {r : VolumeII.Cases.Row} {a : VolumeII.Plant.T} (p : means x r a),
    means x r.swap (-a)

-- VolumeII.Packed.zero
def volumeClaim302 : Prop :=
  ∀ (v : Input),
    means v (0,0) 0

-- VolumeII.Packed.atom
def volumeClaim303 : Prop :=
  ∀ (k i : ℕ),
    read (unit k) i = if k=i then 1 else 0

-- VolumeII.Packed.basis
def volumeClaim304 : Prop :=
  ∀ (v : Input) {j : ℕ} (l : j < 78),
    means v (unit (2*j)) (v (j:J)).1 ∧ means v (unit (2*j+1)) (v (j:J)).2

end VolumeII.Packed

-- VolumeII/Parity.lean
namespace VolumeII.Parity
open Finset

-- VolumeII.Parity.twice
def volumeClaim305 : Prop :=
  ∀ (a : Eqns),
    a+a = 0

-- VolumeII.Parity.survive
def volumeClaim306 : Prop :=
  ∀ (f : Label → Eqns),
    ∃ s : Mask, 4 ≤ s.card ∧ ∑ i ∈ s, f i = 0

-- VolumeII.Parity.eval
def volumeClaim307 : Prop :=
  ∀ (s : Mask) (f : Label → Eqns) (j : Fin 4),
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j

-- VolumeII.Parity.early
def volumeClaim308 : Prop :=
  ∀ (a b c d : Label → ZMod 2),
    ∃ s : Mask, 4 ≤ s.card ∧ (∑ i ∈ s, a i) = 0 ∧ (∑ i ∈ s, b i) = 0 ∧
      (∑ i ∈ s, c i) = 0 ∧ (∑ i ∈ s, d i) = 0

-- VolumeII.Parity.early_disabled
def volumeClaim309 : Prop :=
  ∀ (a b : Label → ZMod 2) (x : Label),
    ∃ s : Mask, 4 ≤ s.card ∧ x ∉ s ∧ (∑ i ∈ s, a i) = 0 ∧ (∑ i ∈ s, b i) = 0

end VolumeII.Parity

-- VolumeII/Physical.lean
namespace VolumeII.Network
open Plant Cuts Finset

-- VolumeII.Network.difference_zero
def volumeClaim310 : Prop :=
  ∀ (z y : State),
    difference z y = origin → z = y

-- VolumeII.Network.linear_step
def volumeClaim311 : Prop :=
  ∀ (h : Response) (p : Actions) (z y : State) (a : Act),
    evolve h p (difference z y) a = difference (evolve h p z a) (evolve h p y a)

-- VolumeII.Network.zero_step
def volumeClaim312 : Prop :=
  ∀ (h : Response) (p : Actions) (a : Act),
    evolve h p origin a = origin

-- VolumeII.Network.trace_kernel
def volumeClaim313 : Prop :=
  ∀ (h : Response) (past : Actions) (z y : State) (w : Actions),
    record h past z w = record h past y w ↔
      record h past (difference z y) w = record h past origin w

-- VolumeII.Network.quiet_walk
def volumeClaim314 : Prop :=
  ∀ (r : Strategy) (h : Response) (p : Actions),
    walk h p origin r = quietPath r

-- VolumeII.Network.same_walk
def volumeClaim315 : Prop :=
  ∀ (r : Strategy) (h : Response) (p : Actions) (z : State) (e : record h p z (quietPath r) = record h p origin (quietPath r)),
    walk h p z r = quietPath r

-- VolumeII.Network.always
def volumeClaim316 : Prop :=
  ∀ (w : Actions) (h : Response) (p : Actions) (z : State),
    walk h p z (predetermined w) = w

-- VolumeII.Network.physical_feedback
def volumeClaim317 : Prop :=
  ∀ (H : Set Response) (ne : H.Nonempty) (budget : Actions → Prop),
    AdaptiveRecovery H budget ↔ FixedRecovery H budget

-- VolumeII.Network.required_roster
def volumeClaim318 : Prop :=
  ∀ (w : Cuts.Plan) (s : Mask) (n : s.card = 4) (h : CanRecover (w.map (fire sᶜ))),
    s ⊆ Covering.roster (atLabel w)

-- VolumeII.Network.serve_roster
def volumeClaim319 : Prop :=
  ∀ (s r live : Mask) (n : s.card = 4) (a : s ⊆ r) (b : s ⊆ live),
    CanRecover ((useTwice r).map (fire liveᶜ))

-- VolumeII.Network.physical_notice
def volumeClaim320 : Prop :=
  ∀ (k b m : ℕ) (a : 4 ≤ k) (d : k ≤ 8) (l : 2*k ≤ b) (u : b ≤ 2*k+1),
    PhysicalNotice m b ↔ Covering.messages k ≤ m

end VolumeII.Network

-- VolumeII/Placement.lean
namespace VolumeII.Placement
open Finset

-- VolumeII.Placement.minimum
def volumeClaim321 : Prop :=
  ∀ (t g f : ℕ) (a : ℕ → ℕ) (h : Holds t g f a),
    required t g f ≤ ∑ j ∈ range (t+g), a j

-- VolumeII.Placement.floors
def volumeClaim322 : Prop :=
  ∀ (b x : ℕ) (h : 0 < b),
    ∑ j ∈ range b, (x+j)/b = x

-- VolumeII.Placement.step
def volumeClaim323 : Prop :=
  ∀ (b n i j : ℕ),
    spread b n i j + (i*n+j)/b = ((i+1)*n+j)/b

-- VolumeII.Placement.row_sum
def volumeClaim324 : Prop :=
  ∀ (b n i : ℕ) (h : 0 < b),
    ∑ j ∈ range b, spread b n i j = n

-- VolumeII.Placement.col_sum
def volumeClaim325 : Prop :=
  ∀ (b n j m : ℕ) (hj : j < b),
    ∑ i ∈ range m, spread b n i j = (m*n+j)/b

-- VolumeII.Placement.robust_spread
def volumeClaim326 : Prop :=
  ∀ {t : ℕ} (pos : 0 < t) (g f i : ℕ),
    Holds t g f (spread (t+g) (required t g f) i)

-- VolumeII.Placement.capacity_iff
def volumeClaim327 : Prop :=
  ∀ (m t g f slots : ℕ) (pos : 0 < t),
    (∃ a : ℕ → ℕ → ℕ, (∀ i ∈ range m, Holds t g f (a i)) ∧
       ∀ j ∈ range (t+g), ∑ i ∈ range m, a i j ≤ slots) ↔
       m * required t g f ≤ (t+g)*slots

-- VolumeII.Placement.bank_slots
def volumeClaim328 : Prop :=
  ∀ (b m k L : ℕ) (hm : 0 < m),
    (∃ a : ℕ → ℕ, (∀ j ∈ range b, m*a j ≤ L) ∧ k ≤ ∑ j ∈ range b, a j) ↔
      k ≤ b*(L/m)

-- VolumeII.Placement.purchase
def volumeClaim329 : Prop :=
  ∀ (c d : ℝ),
    12*c+3*d ≤ 16*c+2*d ↔ d ≤ 4*c

-- VolumeII.Placement.two_three
def volumeClaim330 : Prop :=
  4*required 1 1 1 = 16 ∧ 4*required 2 1 1 = 12 ∧ 4*(3/4) < required 3 1 1

end VolumeII.Placement

-- VolumeII/Plant.lean
namespace VolumeII.Plant

-- VolumeII.Plant.trit
def volumeClaim331 : Prop :=
  ∀ (x : T),
    x + x = -x

-- VolumeII.Plant.passive_B
def volumeClaim332 : Prop :=
  ∀ (z : State) (j : J),
    physicalB (tick z) j = z.s (j+1) - z.x j - z.y j

-- VolumeII.Plant.command_B
def volumeClaim333 : Prop :=
  ∀ (z : State) (e : J → Bool),
    physicalB (call e z) = physicalB z

-- VolumeII.Plant.reversible
def volumeClaim334 : Prop :=
  ∀ (z : State),
    rewind (tick z) = z ∧ tick (rewind z) = z

-- VolumeII.Plant.involution
def volumeClaim335 : Prop :=
  ∀ (z : State) (e : J → Bool),
    call e (call e z) = z

-- VolumeII.Plant.moving_row
def volumeClaim336 : Prop :=
  ∀ (z : State) (t r : T) (j : J),
    row (t+1) r (tick z) j = row t r z j + (r-t-1)*z.c

-- VolumeII.Plant.two_rows
def volumeClaim337 : Prop :=
  ∀ {a b x y u v : T} (ab : a ≠ b) (ha : x+a*y = u+a*v) (hb : x+b*y = u+b*v),
    x = u ∧ y = v

-- VolumeII.Plant.Same.tickStep
def volumeClaim338 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State} (h : Same m t z w),
    Same m (t+1) (tick z) (tick w)

-- VolumeII.Plant.Same.command
def volumeClaim339 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State} (h : Same m t z w) (i : I),
    Same m t (call (m t i) z) (call (m t i) w)

-- VolumeII.Plant.Same.center
def volumeClaim340 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State} (h : Same m t z w),
    z.c = w.c

-- VolumeII.Plant.Same.visit
def volumeClaim341 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State} (h : Same m t z w) (n : ℕ),
    z.s n = w.s n

-- VolumeII.Plant.Same.sums
def volumeClaim342 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State} (h : Same m t z w),
    z.s = w.s

-- VolumeII.Plant.Same.atPhase
def volumeClaim343 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State} (h : Same m t z w) (n : ℕ) (i : I) (j : J) (hit : m (t+n) i j = true),
    row t (t+n) z j = row t (t+n) w j

-- VolumeII.Plant.Same.visible
def volumeClaim344 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State} (h : Same m t z w),
    Visible m t z w

-- VolumeII.Plant.Visible.tickStep
def volumeClaim345 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State} (h : Visible m t z w),
    Visible m (t+1) (tick z) (tick w)

-- VolumeII.Plant.Visible.command
def volumeClaim346 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State} (h : Visible m t z w) (i : I),
    Visible m t (call (m t i) z) (call (m t i) w)

-- VolumeII.Plant.continuation_iff
def volumeClaim347 : Prop :=
  ∀ {I : Type} {m : VolumeII.Plant.Menu I} {t : VolumeII.Plant.T} {z w : VolumeII.Plant.State},
    Same m t z w ↔ Visible m t z w

end VolumeII.Plant

-- VolumeII/Prices.lean
namespace VolumeII.ExactRisk
open Supply

-- VolumeII.ExactRisk.exact_table
def volumeClaim348 : Prop :=
  computed = recorded

-- VolumeII.ExactRisk.qualification
def volumeClaim349 : Prop :=
  criteriaOn computed = true

-- VolumeII.ExactRisk.thresholds
def volumeClaim350 : Prop :=
  radiiOn computed = true

end VolumeII.ExactRisk

-- VolumeII/ProbeTrace.lean
namespace VolumeII.Dual
open Plant Arrival Packed Parity Commands Clock Deadline Finset
open Cases (Row add)

-- VolumeII.Dual.contribution
def volumeClaim351 : Prop :=
  ∀ (z : Row) (i j : ℕ) {a : Row} (v : valid a),
    valid (select z i j a) ∧ ∀ k, Packed.read (select z i j a) k =
      Packed.read a (156*j+k) * Packed.read z i

-- VolumeII.Dual.product
def volumeClaim352 : Prop :=
  ∀ (z : Row) {ab : Row × Row} (v : valid ab.1) (w : valid ab.2) (m : ℕ),
    valid (applySeed z ab m) ∧ ∀ k, Packed.read (applySeed z ab m) k =
      ∑ j ∈ range m, (Packed.read ab.1 (156*j+k)*Packed.read z (2*j) +
        Packed.read ab.2 (156*j+k)*Packed.read z (2*j+1))

-- VolumeII.Dual.sample_eq
def volumeClaim353 : Prop :=
  ∀ {l : Script} {s n k : ℕ} (f : timed n 0 l) (z r : Row) (vr : valid r) (hk : k < 156) (supp : ∀ q, q ∉ Ico 78 n → weight r k q = 0),
    Packed.read (sample s l r z) k = decode n r k (K (history s l) (seed z))

end VolumeII.Dual

-- VolumeII/Purchases.lean
namespace VolumeII.ExactRisk
open Supply

-- VolumeII.ExactRisk.installation0to3
def volumeClaim354 : Prop :=
  List.map (solveOn recorded) [0, 1, 2, 3] =
      [123031/84672, 605939/423360, 568499/423360, 57015013/46061568]

-- VolumeII.ExactRisk.installation4to7
def volumeClaim355 : Prop :=
  List.map (solveOn recorded) [4, 5, 6, 7] =
      [54373/37632, 65434316033/46700926272, 13568318535601/11212509761376, 1577793665123002750088000390113464143/1373097640876446916000409890986647712]

-- VolumeII.ExactRisk.installation8to11
def volumeClaim356 : Prop :=
  List.map (solveOn recorded) [8, 9, 10, 11] =
      [87733/60480, 628029151/454603968, 67822229/52157952, 2283236690353/1928881080000]

-- VolumeII.ExactRisk.installation12to15
def volumeClaim357 : Prop :=
  List.map (solveOn recorded) [12, 13, 14, 15] =
      [853088899961/598603182912, 1391757594580273217238707145/1033005158788791424928620544, 26759010953626604727621963261551/22897715186857190797669599055008, 5178676314929885019863033/4537874387841552412200000]

-- VolumeII.ExactRisk.installation16to19
def volumeClaim358 : Prop :=
  List.map (solveOn recorded) [16, 17, 18, 19] =
      [122051/84672, 320219041/238436352, 268119379/252280224, 42586933122845581/42566816397008736]

-- VolumeII.ExactRisk.installation20to23
def volumeClaim359 : Prop :=
  List.map (solveOn recorded) [20, 21, 22, 23] =
      [39190518021119/28001402956800, 249134067644870796855418702098065/192058881881835584558094615450624, 21029540726169564501700210387/22000935704628163648085360640, 3383351097699245260610761181/3543825722070634756374528000]

-- VolumeII.ExactRisk.installation24to27
def volumeClaim360 : Prop :=
  List.map (solveOn recorded) [24, 25, 26, 27] =
      [473909047/382427136, 8699746536529/7393678935552, 3569663277564875/4003627610439072, 3569663277564875/4003627610439072]

-- VolumeII.ExactRisk.installation28to31
def volumeClaim361 : Prop :=
  List.map (solveOn recorded) [28, 29, 30, 31] =
      [3135116564477341806503726955287/2600277238672917278031235058688, 8699746536529/7393678935552, 2860754292028185428561176703/3302848659665175278321664000, 2860754292028185428561176703/3302848659665175278321664000]

-- VolumeII.ExactRisk.installation32to35
def volumeClaim362 : Prop :=
  List.map (solveOn recorded) [32, 33, 34, 35] =
      [122711/84672, 25121351/17696448, 21737287/16553376, 278102734438577/227587799458656]

-- VolumeII.ExactRisk.installation36to39
def volumeClaim363 : Prop :=
  List.map (solveOn recorded) [36, 37, 38, 39] =
      [37810833209/26351619840, 1576352505745094020516861109/1136509574228777427493651200, 37433457291480332814843643603/31467661357712663111354726400, 1577793665123002750088000390113464143/1373097640876446916000409890986647712]

-- VolumeII.ExactRisk.installation40to43
def volumeClaim364 : Prop :=
  List.map (solveOn recorded) [40, 41, 42, 43] =
      [243542527/170106048, 234692340329879/171495264975552, 2953402962598307/2330063087448096, 2283236690353/1928881080000]

-- VolumeII.ExactRisk.installation44to47
def volumeClaim365 : Prop :=
  List.map (solveOn recorded) [44, 45, 46, 47] =
      [3492485136046529195667511199/2484836598415029129395308800, 1391757594580273217238707145/1033005158788791424928620544, 26759010953626604727621963261551/22897715186857190797669599055008, 5178676314929885019863033/4537874387841552412200000]

-- VolumeII.ExactRisk.installation48to51
def volumeClaim366 : Prop :=
  List.map (solveOn recorded) [48, 49, 50, 51] =
      [2299145305/1689375744, 993750761250935/769790311492608, 285492266629301/284252048452827, 1140206127435419647961755726391/1143207176584005862670030508000]

-- VolumeII.ExactRisk.installation52to55
def volumeClaim367 : Prop :=
  List.map (solveOn recorded) [52, 53, 54, 55] =
      [5645410296247402411594958531/4265148243521342107472855040, 1743959691949237225106458987/1362193865637239268176256000, 6037571280359907863521658717/6349476393832081860919296000, 6037571280359907863521658717/6349476393832081860919296000]

-- VolumeII.ExactRisk.installation56to59
def volumeClaim368 : Prop :=
  List.map (solveOn recorded) [56, 57, 58, 59] =
      [4735200646231/4037183990784, 4735200646231/4037183990784, 3569663277564875/4003627610439072, 3569663277564875/4003627610439072]

-- VolumeII.ExactRisk.installation60to63
def volumeClaim369 : Prop :=
  List.map (solveOn recorded) [60, 61, 62, 63] =
      [1133062173453727339146497/966934956660436907136000, 1133062173453727339146497/966934956660436907136000, 2860754292028185428561176703/3302848659665175278321664000, 2860754292028185428561176703/3302848659665175278321664000]

-- VolumeII.ExactRisk.all_installations
def volumeClaim370 : Prop :=
  masks.map (solveOn computed) = operatingCosts

-- VolumeII.ExactRisk.portfolios
def volumeClaim371 : Prop :=
  tradeOn (solveOn computed) = true

end VolumeII.ExactRisk

-- VolumeII/Questions.lean
namespace VolumeII.Questions
open Finset

-- VolumeII.Questions.twice
def volumeClaim372 : Prop :=
  ∀ {I : Type} [DecidableEq I] (i : I),
    Function.Involutive (flip i)

-- VolumeII.Questions.half
def volumeClaim373 : Prop :=
  ∀ {I : Type} [DecidableEq I] [Fintype I] (i : I) (f : Finset I → ℕ) (h : ∀ s, f s + f (flip i s) = 1),
    2 * ∑ s, f s = 2 ^ Fintype.card I

-- VolumeII.Questions.total
def volumeClaim374 : Prop :=
  ∀ {I : Type} [DecidableEq I] [Fintype I] [Nonempty I],
    4 * (∑ s : Finset I, (s.card+1)/2) = (Fintype.card I + 1)*2^Fintype.card I

-- VolumeII.Questions.forced
def volumeClaim375 : Prop :=
  ∀ {I : Type} {X : Type} (answer : I → X → Bool) (selected : Finset I) (h : distinguishes answer selected) (i : I) (x y : X) (ne : x ≠ y) (same : ∀ j, j ≠ i → answer j x = answer j y),
    i ∈ selected

-- VolumeII.Questions.leaf_bound
def volumeClaim376 : Prop :=
  ∀ {I : Type} {X : Type} (answer : I → X → Bool) {n : ℕ} {s : Finset X} (tree : Tree answer n s),
    s.card ≤ 2^n

end VolumeII.Questions

-- VolumeII/R4Damage.lean
namespace R4
open Finset

-- R4.splitBudget
def volumeClaim377.{u_1} : Prop :=
  ∀ {I : Type u_1} [DecidableEq I] (F : Finset I) (s t : ℕ) (hb : F.card < 1+s+2*t),
    ∃ D L R : Finset I, D ⊆ F ∧ D.card ≤ s ∧ L.card ≤ t ∧ R.card ≤ t ∧
      F ⊆ D ∪ L ∪ R

-- R4.diff_mem
def volumeClaim378.{u_1, u_2} : Prop :=
  ∀ {I : Type u_1} {Y : I → Type u_2} {i : I} {U : Finset I} {A B : LetterSet Y},
    i ∈ differences U A B ↔ i ∈ U ∧ ¬ ∃ y, y ∈ A i ∧ y ∈ B i

-- R4.commonWord
def volumeClaim379.{u_1, u_2} : Prop :=
  ∀ {I : Type u_1} [DecidableEq I] {Y : I → Type u_2} (U : Finset I) (s t : ℕ) (A B : LetterSet Y) (ha : ∀ i, (A i).Nonempty) (hb : ∀ i, (B i).Nonempty),
    (∃ r, Accepted U s t A r ∧ Accepted U s t B r) ↔
      (differences U A B).card < 1+s+2*t

-- R4.eraseDiff
def volumeClaim380.{u_1, u_2} : Prop :=
  ∀ {I : Type u_1} [DecidableEq I] {Y : I → Type u_2} (U : Finset I) (q : ℕ) (A B : LetterSet Y),
    (differences U A B).card < q ↔ ∃ D ⊆ U, D.card < q ∧ differences (U \ D) A B = ∅

end R4

-- VolumeII/R4Nine.lean
namespace R4.Nine
open Finset GSP.Schedules GSP.Nine

-- R4.Nine.one
def volumeClaim381 : Prop :=
  optimum 1 4

-- R4.Nine.five
def volumeClaim382 : Prop :=
  optimum 5 8

-- R4.Nine.forced
def volumeClaim383 : Prop :=
  ∀ (U : Menu),
    covers row 5 U ↔ A ∪ B ⊆ U

-- R4.Nine.mixedPrice
def volumeClaim384 : Prop :=
  ∀ (U : Menu) (h : mixed U),
    8 ≤ U.card

-- R4.Nine.misses
def volumeClaim385 : Prop :=
  row C ∧ mixed (univ.erase 8) ∧ ¬covers row 5 (univ.erase 8)

end R4.Nine

-- VolumeII/Randomization.lean
namespace VolumeII.Randomization
open Finset

-- VolumeII.Randomization.average
def volumeClaim386 : Prop :=
  ∀ {Z : Type} [Fintype Z] (p : Z → ℝ) (pos : ∀ z, 0 ≤ p z) (a : ∑ z, p z = 1) (g : Z → ℝ) (x : ℝ),
    (x - ∑ z, p z * g z)^2 ≤ ∑ z, p z * (x-g z)^2

-- VolumeII.Randomization.garbling
def volumeClaim387 : Prop :=
  ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (p : X → Y → ℝ) (pos : ∀ x y, 0 ≤ p x y) (K : Y → Z → ℝ) (ok : ∀ y z, 0 ≤ K y z) (mass : ∀ y, ∑ z, K y z = 1) (target : X → ℝ) (g : Z → ℝ),
    ∃ f : Y → ℝ, (∑ x, ∑ y, p x y * (target x - f y)^2) ≤
       ∑ x, ∑ z, (∑ y, p x y * K y z) * (target x - g z)^2

-- VolumeII.Randomization.mean_gap
def volumeClaim388 : Prop :=
  ∀ {U V : Type} {m k : ℕ} (h : k ≤ m) [Fintype U] [Fintype V] (gap : U → V → ℕ) (count : Fintype.card V = m-k+1) (i : V) (p : U → ℝ) (mass : ∑ u, p u = 1) (total : ∀ u, ∑ j, gap u j = k) (swap : ∀ j, ∃ σ : U ≃ U, ∀ u, p (σ u) = p u ∧ gap (σ u) i = gap u j),
    (∑ u, p u * gap u i) + 1 = (m+1 : ℝ)/(m-k+1)

-- VolumeII.Randomization.minimax_lower
def volumeClaim389 : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (cost : U → V → ℝ) (p : U → ℝ) (mass : ∑ u, p u = 1) (v : ℝ) (equal : ∀ u, ∑ j, cost u j = Fintype.card V * v),
    ∃ j, v ≤ ∑ u, p u * cost u j

end VolumeII.Randomization

-- VolumeII/Ranked.lean
namespace VolumeII.Critical
open Dual Arrival Commands Decoders Packed
open Cases (Row)
open scoped Classical

-- VolumeII.Critical.from_profile
def volumeClaim390 : Prop :=
  ∀ {l : Script} {m k : ℕ} {cs : List (ℕ × Row)} (hm : 78 ≤ m) (p : Profile l m k cs) {s : ℕ} (hs : s < 256) (ha : 4 ≤ (survivors s).card),
    Ranks l m s cs

-- VolumeII.Critical.last_tick_table
def volumeClaim391 : Prop :=
  ∀ (s : ℕ) (hs : s < 256) (ha : 4 ≤ (survivors s).card),
    Ranks plan16 255 s failed16 ∧ Ranks plan17 249 s failed17 ∧
    Ranks plan18 247 s failed18 ∧ Ranks plan19 240 s failed19 ∧
    Ranks plan20 238 s failed20 ∧ Ranks plan21 236 s failed21 ∧
    Ranks planControl 263 s failedControl

end VolumeII.Critical

-- VolumeII/RecordRank.lean
namespace VolumeII.Arrival
open Plant Finset Deadline
open scoped Classical

-- VolumeII.Arrival.characterize
def volumeClaim392 : Prop :=
  ∀ (h : Pattern) (n : ℕ) (hn : 78 ≤ n) (z w : State),
    centers h n z = centers h n w ↔ signature h n z = signature h n w

-- VolumeII.Arrival.signature_onto
def volumeClaim393 : Prop :=
  ∀ (h : Pattern) (n : ℕ),
    Function.Surjective (signature h n)

-- VolumeII.Arrival.rank_identity
def volumeClaim394 : Prop :=
  ∀ (h : Pattern) (n : ℕ) (hn : 78 ≤ n),
    Fintype.card (Output h n) = 3^79 * Fintype.card (Tail h n)

end VolumeII.Arrival

-- VolumeII/Reduction.lean
namespace VolumeII.Arrival
open Plant Finset Deadline

-- VolumeII.Arrival.first_cancelled
def volumeClaim395 : Prop :=
  ∀ (h : Pattern) (x : Input),
    initial (prepared h x) = x

-- VolumeII.Arrival.match_records
def volumeClaim396 : Prop :=
  ∀ (h : Pattern) (n : ℕ) (x y : Input) (r : ∀ q ∈ Ico 78 n, K h x q = K h y q),
    agree h (prepared h x) (prepared h y) n

-- VolumeII.Arrival.reduction
def volumeClaim397 : Prop :=
  ∀ (h : Pattern) (n : ℕ) (hn : 78 ≤ n),
    lossless h n ↔ reduced h n

-- VolumeII.Arrival.local_pair
def volumeClaim398 : Prop :=
  ∀ (h : Pattern) (v w : Input) (j : J) (n : ℕ) (e : v j = w j),
    homogeneous h v j n = homogeneous h w j n

-- VolumeII.Arrival.supported
def volumeClaim399 : Prop :=
  ∀ {n : ℕ} {w : Plan} {s : Parity.Mask} (h : reduced (mask w s) n),
    FitsRows w Network.contacts n s

-- VolumeII.Arrival.full_rows
def volumeClaim400 : Prop :=
  ∀ {n : ℕ} {w : Plan} {s : Parity.Mask} (h : lossless (mask w s) n),
    FitsRows w Network.contacts n s

-- VolumeII.Arrival.physical_fixed_lower
def volumeClaim401 : Prop :=
  ∀ (n calls : ℕ) (w : Plan) (charge : paid w ≤ calls) (h : ∀ s : Parity.Mask, 4 ≤ s.card → lossless (mask w s) n),
    16 ≤ calls ∧ 252 ≤ calls+n

end VolumeII.Arrival

-- VolumeII/Reports.lean
namespace VolumeII.Covering
open Finset

-- VolumeII.Covering.terminal
def volumeClaim402 : Prop :=
  ∀ {ok bad : S} {k : ℕ} (hk : 4 ≤ k) (fit : ok ⊆ badᶜ),
    settled ok bad k ↔ 4 ≤ ok.card ∨ 8 ≤ k+bad.card

-- VolumeII.Covering.query_price
def volumeClaim403 : Prop :=
  ∀ (k : ℕ) (lo : 4 ≤ k) (hi : k < 8),
    (∀ ok bad : S, ok ⊆ badᶜ → 11-k ≤ ok.card+bad.card → settled ok bad k) ∧
    (∀ asked : S, asked.card = 10-k → ∃ ok bad : S,
       ok ∪ bad = asked ∧ ok ⊆ badᶜ ∧ ¬ settled ok bad k)

-- VolumeII.Covering.worst_prefix
def volumeClaim404 : Prop :=
  ∀ (w : P → ℕ) (b : ℕ) (budget : ∑ i, w i = b),
    ∃ F : S, F.card = 4 ∧ delayed b ≤ 8+∑ i ∈ F, w i

-- VolumeII.Covering.balanced_prefix
def volumeClaim405 : Prop :=
  ∀ (b : ℕ) (l : b ≤ 16),
    ∃ w : P → ℕ, (∑ i, w i) = b ∧ (∀ i, w i ≤ 2) ∧
      ∀ F : S, F.card = 4 → 8+∑ i ∈ F, w i ≤ delayed b

-- VolumeII.Covering.late_notice
def volumeClaim406 : Prop :=
  ∀ (b : ℕ) (l : b ≤ 16),
    IsLeast {v : ℕ | ∃ w : P → ℕ, (∑ i, w i) = b ∧
       ∀ F : S, F.card = 4 → 8 + ∑ i ∈ F, w i ≤ v} (delayed b)

end VolumeII.Covering

-- VolumeII/Scan.lean
namespace VolumeII.Cuts
open Finset

-- VolumeII.Cuts.none_pass
def volumeClaim407 : Prop :=
  ∀ {F s : Finset L} (v w : W) (bad : ¬ F ⊆ s ∪ v.toFinset),
    ∃ u, scan F s (v++w) = scan F u w

-- VolumeII.Cuts.at_most_one
def volumeClaim408 : Prop :=
  ∀ {F : Finset L} (s : Finset L) (v w : W) (bad : ¬ F ⊆ v.toFinset),
    ∃ u, scan F s (v++w) ≤ 1 + scan F u w

-- VolumeII.Cuts.scan_bound
def volumeClaim409 : Prop :=
  ∀ (F : Finset L) (vs : List W) (s : Finset L) (bad : ∀ v ∈ vs, ¬ F ⊆ v.toFinset),
    scan F s vs.flatten ≤ vs.length

-- VolumeII.Cuts.check_scan
def volumeClaim410 : Prop :=
  ∀ {p : ℕ} {w : W} (hp : 0 < p) (F : Finset L) (cert : p ≤ scan F ∅ w) (vs : List W) (e : vs.flatten = w) (len : vs.length ≤ p),
    ∃ v ∈ vs, ∀ i ∈ F, i ∈ v

-- VolumeII.Cuts.all_scans
def volumeClaim411 : Prop :=
  ∀ {p : ℕ} {w : W} (hp : 0 < p) (cert : p ≤ scan univ ∅ w),
    Safe p w

-- VolumeII.Cuts.schedules_0_4
def volumeClaim412 : Prop :=
  ∀ (z : ℕ) (hz : z ≤ 4),
    robust z (examplePlan z)

-- VolumeII.Cuts.last_projection
def volumeClaim413 : Prop :=
  Safe 6 (omitPhase 2 (examplePlan 5))

end VolumeII.Cuts

-- VolumeII/Service.lean
namespace VolumeII.Service
open Finset

-- VolumeII.Service.calibration_collision
def volumeClaim414 : Prop :=
  ∀ {X : Type} {Y : Type} (o : X → Y) (valid : X → Prop) (a b : X) (_ha : valid a) (_hb : ¬valid b) (e : o a = o b),
    ¬ ∃ f : Y → Prop, f (o a) ∧ ¬ f (o b)

-- VolumeII.Service.alarm_costs
def volumeClaim415 : Prop :=
  (3/4 : ℚ)*(7/4) + 1/4 = 25/16 ∧
    (3/4 : ℚ)*(3/2) + 1/4 = 11/8 ∧
    (3 : ℚ) + 16*(25/16) = 6 + 16*(11/8) ∧
    (3 : ℚ) + 24*(25/16) = 81/2 ∧ (6 : ℚ) + 24*(11/8) = 39 ∧
    (1/2 : ℚ)*(3/4)*(1/20) = 3/160 ∧
    (3/2 : ℚ) + 1/2*(2/4+(2+1+1)/(4*20)) = 71/40 ∧
    (71/40 : ℚ) > 7/4

-- VolumeII.Service.mixture
def volumeClaim416 : Prop :=
  ∀ (p : ℝ),
    (p*(3/160) ≤ 1/100 ↔ p ≤ 8/15) ∧
    (p ≤ 8/15 → 24 * (3/4*p*(7/4-3/2)) < 3) ∧
    (30 : ℝ)*(3/4*(8/15)*(7/4-3/2)) = 3

-- VolumeII.Service.orthogonal_gain
def volumeClaim417 : Prop :=
  ∀ {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] (p : X → ℝ) (φ : I → X → ℝ) (b : I → ℝ) (ortho : ∀ i j, ∑ x, p x * φ i x * φ j x = if i = j then 1 else 0),
    ∑ x, p x * (∑ i, b i * φ i x)^2 = ∑ i, (b i)^2

-- VolumeII.Service.pair_coefficient
def volumeClaim418 : Prop :=
  ∀ (b r s : ℝ),
    (b*r*s)^2 = b^2*r^2*s^2

-- VolumeII.Service.conditional_variance
def volumeClaim419 : Prop :=
  ∀ {I : Type} [Fintype I] (p d : I → ℝ) (m : ℝ) (mass : ∑ i, p i = 1) (mean : ∑ i, p i*d i = m),
    ∑ i, p i * (d i)^2 / 2 = m^2/2 + ∑ i, p i * (d i - m)^2 / 2

-- VolumeII.Service.shared_pair
def volumeClaim420 : Prop :=
  ∀ {I : Type} [Fintype I] (p d : I → ℝ),
    (∑ i, ∑ j, p i*p j*(d i*d j)/2) = (∑ i, p i*d i)^2/2

-- VolumeII.Service.paired_stand
def volumeClaim421 : Prop :=
  ∀ (a b c q : ℝ) (ab : q ≤ a+b) (bc : q ≤ b+c) (ac : q ≤ a+c),
    3*q/2 ≤ a+b+c ∧ q/2 + q/2 = q ∧ q/2 + q/2 + q/2 = 3*q/2

-- VolumeII.Service.bayes
def volumeClaim422 : Prop :=
  ∀ (m b c y : ℝ) (hm : 0 < m),
    loss m b c y = c - b^2/m + m*(y-b/m)^2 ∧ c - b^2/m ≤ loss m b c y

-- VolumeII.Service.compression
def volumeClaim423 : Prop :=
  ∀ {I : Type} [DecidableEq I] (A B : Finset I) (h : A ⊆ B) (fee op : ℝ) (p : 0 ≤ fee),
    fee * A.card + op ≤ fee * B.card + op

-- VolumeII.Service.bellman
def volumeClaim424 : Prop :=
  ∀ {A B : Type} (ok : A → B → Prop) (cost : A → B → ℝ) (tail best : B → ℝ) (lb : ∀ a b, ok a b → best b ≤ cost a b) (witness : ∀ b, ∃ a, ok a b ∧ best b = cost a b) (v : ℝ),
    (∀ a b, ok a b → v ≤ cost a b + tail b) ↔ ∀ b, v ≤ best b + tail b

-- VolumeII.Service.robust_box
def volumeClaim425 : Prop :=
  ∀ {I : Type} [Fintype I] (w : I → ℝ) (r : ℝ) (hr : 0 ≤ r),
    (∀ l : I → ℝ, (∀ i, 1-r ≤ l i ∧ l i ≤ 1+r) → ∑ i, l i * w i ≤ 0) ↔
      r * ∑ i, |w i| ≤ -(∑ i, w i)

-- VolumeII.Service.degraded_channel
def volumeClaim426 : Prop :=
  ∀ {A : Type} (old new : A → ℝ) (k : A) (simulates : ∀ a, old a ≤ new a) (fixed : new k = old k) (won : ∀ a, old k ≤ old a),
    ∀ a, new k ≤ new a

-- VolumeII.Service.flip
def volumeClaim427 : Prop :=
  (3/4 : ℚ) * (1-2*(1/6)) = 1/2

end VolumeII.Service

-- VolumeII/Signals.lean
namespace VolumeII.Signals
open Finset

-- VolumeII.Signals.symmetry
def volumeClaim428 : Prop :=
  ∀ {I : Type} [Fintype I] (r : I → ℝ) (y x : I → Bool),
    cond r y x = cond r x y

-- VolumeII.Signals.total
def volumeClaim429 : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (r : I → ℝ) (y : I → Bool),
    ∑ x, cond r y x = 1

-- VolumeII.Signals.posterior
def volumeClaim430 : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (r : I → ℝ) (S : Finset I) (y : I → Bool),
    ∑ x, cond r y x * chi S x = attenuation r S * chi S y

-- VolumeII.Signals.orthogonality
def volumeClaim431 : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (S T : Finset I),
    ∑ x, fair x * chi S x * chi T x = if S = T then 1 else 0

-- VolumeII.Signals.walsh
def volumeClaim432 : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (r : I → ℝ) (b : Finset I → ℝ) (y : I → Bool),
    predict r (fun x => ∑ S, b S * chi S x) y =
      ∑ S, (b S * attenuation r S) * chi S y

-- VolumeII.Signals.variance_drop
def volumeClaim433 : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (r : I → ℝ) (f : (I → Bool) → ℝ) (y : I → Bool),
    (∑ x, cond r y x * ((f x)^2 - (f x-predict r f y)^2)) = (predict r f y)^2

-- VolumeII.Signals.gain
def volumeClaim434 : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (r : I → ℝ) (b : Finset I → ℝ),
    let f := fun x => ∑ S, b S * chi S x
    (∑ y, fair y * ∑ x, cond r y x * ((f x)^2 - (f x-predict r f y)^2)) =
      ∑ S, (b S * attenuation r S)^2

-- VolumeII.Signals.greedy
def volumeClaim435 : Prop :=
  (1/10 : ℚ)^2 / (1:ℚ)^2 = 1/100

end VolumeII.Signals

-- VolumeII/Stamps.lean
namespace VolumeII.Dual
open Packed Parity Commands Clock
open Cases (Row)

-- VolumeII.Dual.stamped
def volumeClaim436 : Prop :=
  ∀ {α : Type} {check : ℕ → α → Bool} {l : List (ℕ × α)} {s : ℕ} (ok : (stamps check l).testBit s = true),
    ∃ a, (s,a) ∈ l ∧ check s a = true

-- VolumeII.Dual.code
def volumeClaim437 : Prop :=
  ∀ (s : Mask),
    survivors (index s) = s ∧ index s < 256

-- VolumeII.Dual.target
def volumeClaim438 : Prop :=
  ∀ (s : Fin 256),
    ∀ s : Fin 256, (four.testBit s.val = true ↔ (survivors s.val).card = 4) ∧
    (many.testBit s.val = true ↔ 4 ≤ (survivors s.val).card)

end VolumeII.Dual

-- VolumeII/Stationary.lean
namespace VolumeII.Network
open Plant Cuts Finset

-- VolumeII.Network.cost_atLabel
def volumeClaim439 : Prop :=
  ∀ (w : Cuts.Plan),
    Covering.cost (atLabel w) ≤ w.length

-- VolumeII.Network.announced_lower
def volumeClaim440 : Prop :=
  ∀ (w : Cuts.Plan) (s : Mask) (n : s.card = 4) (h : CanRecover (w.map (fire sᶜ))),
    8 ≤ w.length

-- VolumeII.Network.announced_upper
def volumeClaim441 : Prop :=
  ∀ (s live : Mask) (n : s.card = 4) (sub : s ⊆ live),
    (useTwice s).length = 8 ∧ CanRecover ((useTwice s).map (fire liveᶜ))

-- VolumeII.Network.announced_price
def volumeClaim442 : Prop :=
  IsLeast {n | ∀ s : Mask, 4 ≤ s.card → ∃ w : Cuts.Plan, w.length ≤ n ∧
      CanRecover (w.map (fire sᶜ))} 8

-- VolumeII.Network.layout
def volumeClaim443 : Prop :=
  Deadline.Layout contacts

-- VolumeII.Network.deadline252
def volumeClaim444 : Prop :=
  ∀ {w : Deadline.Plan} {ticks calls : ℕ} (h : Deadline.Fixed w contacts ticks) (budget : Deadline.paid w ≤ calls),
    16 ≤ calls ∧ 252 ≤ calls + ticks

end VolumeII.Network

-- VolumeII/TimingExamples.lean
namespace VolumeII.Cases

-- VolumeII.Cases.staggered
def volumeClaim445 : Prop :=
  ranks 234 announced[0]!.2 15 = (235,234,234)

-- VolumeII.Cases.cancellation
def volumeClaim446 : Prop :=
  (ranks 234 burst 15).1 = 163

end VolumeII.Cases

-- VolumeII/Trajectory.lean
namespace VolumeII.Plant

-- VolumeII.Plant.base_tick
def volumeClaim447 : Prop :=
  ∀ {z w : State} (h : EqualBase z w),
    EqualBase (tick z) (tick w)

-- VolumeII.Plant.base_advance
def volumeClaim448 : Prop :=
  ∀ {z w : State} (h : EqualBase z w) (n : ℕ),
    EqualBase (advance z n) (advance w n)

-- VolumeII.Plant.one_visit
def volumeClaim449 : Prop :=
  ∀ {z w : State} (i : ℕ) (h : Quiet z w (i+1)),
    z.s i = w.s i

-- VolumeII.Plant.rotation
def volumeClaim450 : Prop :=
  ∀ (z w : State) {n : ℕ} (hn : 78 ≤ n),
    Quiet z w n ↔ EqualBase z w

-- VolumeII.Plant.pullback
def volumeClaim451 : Prop :=
  ∀ {z w : State} (h : EqualBase z w) (n : ℕ) (t r : T) (j : J),
    row (t+n) r (advance z n) j = row (t+n) r (advance w n) j ↔
      row t r z j = row t r w j

-- VolumeII.Plant.alignment
def volumeClaim452 : Prop :=
  ∀ (t r : T),
    t + (wait t r : T) = r

-- VolumeII.Plant.duration
def volumeClaim453 : Prop :=
  ∀ (t r : T),
    78 ≤ wait t r ∧ wait t r ≤ 80

-- VolumeII.Plant.passive_budget
def volumeClaim454 : Prop :=
  ∀ (t : T) (w : Schedule),
    time t w ≤ 78 + 80*w.length

-- VolumeII.Plant.transport
def volumeClaim455 : Prop :=
  ∀ {z w : State} {e : J → Bool} (h : ∀ j, e j = true → z.x j = w.x j) (t r : T) (j : J),
    row t r (call e z) j = row t r (call e w) j ↔ row t r z j = row t r w j

-- VolumeII.Plant.branch_step
def volumeClaim456 : Prop :=
  ∀ {z w : State} (h : EqualBase z w) (r : T) (e : J → Bool) (u : Schedule),
    (EqualBase (call e z) (call e w) ∧ Reads r (call e z) (call e w) u) ↔
      Reads r z w ((r,e)::u)

-- VolumeII.Plant.trajectory
def volumeClaim457 : Prop :=
  ∀ (u : Schedule) (t : T) (z w : State),
    Trial t z w u ↔ EqualBase z w ∧ Reads t z w u

-- VolumeII.Plant.phase_suffices
def volumeClaim458 : Prop :=
  ∀ (u : Schedule) (t : T) (z w : State) (h : Trial t z w u) (cover : ∀ j, ∃ a ∈ u, ∃ b ∈ u, a.2 j = true ∧ b.2 j = true ∧ a.1 ≠ b.1),
    z = w

end VolumeII.Plant

-- VolumeII/Validation.lean
namespace VolumeII.Rig

-- VolumeII.Rig.recorded
def volumeClaim459 : Prop :=
  empirical = true

-- VolumeII.Rig.deletion
def volumeClaim460 : Prop :=
  ∀ (L item threshold : ℝ),
    threshold < (402*L-item)/401 ↔ item < 402*L-401*threshold

-- VolumeII.Rig.ridge_zero
def volumeClaim461 : Prop :=
  ∀ {I : Type} [Fintype I] (loss penalty : ℝ) (β : I → ℝ) (h : 0 < penalty) (r : 0 ≤ loss) (optimal : loss + penalty * (∑ i, (β i)^2) ≤ 0),
    loss = 0 ∧ ∀ i, β i = 0

-- VolumeII.Rig.study_scope
def volumeClaim462 : Prop :=
  215+265+352+215+402 = 1449 ∧ 5*441 = 2205 ∧ 3*60=180 ∧
    5*60 = 300 ∧ 4*(24+12+3+1) = 160 ∧ (87/215 : ℚ)/2 = 87/430

end VolumeII.Rig

-- VolumeII/Verify1.lean
namespace VolumeII.Bench1
open Bench Sample1 Questions

-- VolumeII.Bench1.source
def volumeClaim463 : Prop :=
  families 1 = (first,second)

-- VolumeII.Bench1.setup
def volumeClaim464 : Prop :=
  (Panel.queries 1).length = 1 ∧ columns 1 = clean ∧
    essentials.map Prod.fst = clean ∧ clean.toFinset.card = 1 ∧
    pairs.length = 2

-- VolumeII.Bench1.depth
def volumeClaim465 : Prop :=
  legal 1 tree 1 = true ∧ leaves tree = pairs.length

-- VolumeII.Bench1.instances
def volumeClaim466 : Prop :=
  witnesses pairs first second = true

-- VolumeII.Bench1.separate
def volumeClaim467 : Prop :=
  Bench.unique (presented pairs) clean

-- VolumeII.Bench1.forcedPairs
def volumeClaim468 : Prop :=
  necessary (presented pairs) essentials = true

-- VolumeII.Bench1.hard
def volumeClaim469 : Prop :=
  truth ∈ presented pairs ∧ others ⊆ presented pairs ∧ truth ∉ others ∧
    others.toFinset.card = 1 ∧ ∀ i : Fin 1,
    (others.toFinset.filter fun x => bit 1 i x ≠ bit 1 i truth).card ≤ 1

-- VolumeII.Bench1.completePlan
def volumeClaim470 : Prop :=
  fits tree first second = true

end VolumeII.Bench1

-- VolumeII/Verify2.lean
namespace VolumeII.Bench2
open Bench Sample2 Questions

-- VolumeII.Bench2.source
def volumeClaim471 : Prop :=
  families 2 = (first,second)

-- VolumeII.Bench2.setup
def volumeClaim472 : Prop :=
  (Panel.queries 2).length = 4 ∧ columns 2 = clean ∧
    essentials.map Prod.fst = clean ∧ clean.toFinset.card = 3 ∧
    pairs.length = 5

-- VolumeII.Bench2.depth
def volumeClaim473 : Prop :=
  legal 4 tree 3 = true ∧ leaves tree = pairs.length

-- VolumeII.Bench2.instances
def volumeClaim474 : Prop :=
  witnesses pairs first second = true

-- VolumeII.Bench2.separate
def volumeClaim475 : Prop :=
  Bench.unique (presented pairs) clean

-- VolumeII.Bench2.forcedPairs
def volumeClaim476 : Prop :=
  necessary (presented pairs) essentials = true

-- VolumeII.Bench2.hard
def volumeClaim477 : Prop :=
  truth ∈ presented pairs ∧ others ⊆ presented pairs ∧ truth ∉ others ∧
    others.toFinset.card = 3 ∧ ∀ i : Fin 4,
    (others.toFinset.filter fun x => bit 4 i x ≠ bit 4 i truth).card ≤ 1

-- VolumeII.Bench2.completePlan
def volumeClaim478 : Prop :=
  fits tree first second = true

end VolumeII.Bench2

-- VolumeII/Verify3.lean
namespace VolumeII.Bench3
open Bench Sample3 Questions

-- VolumeII.Bench3.source
def volumeClaim479 : Prop :=
  families 3 = (first,second)

-- VolumeII.Bench3.setup
def volumeClaim480 : Prop :=
  (Panel.queries 3).length = 13 ∧ columns 3 = clean ∧
    essentials.map Prod.fst = clean ∧ clean.toFinset.card = 8 ∧
    pairs.length = 36

-- VolumeII.Bench3.depth
def volumeClaim481 : Prop :=
  legal 13 tree 6 = true ∧ leaves tree = pairs.length

-- VolumeII.Bench3.instances
def volumeClaim482 : Prop :=
  witnesses pairs first second = true

-- VolumeII.Bench3.separate
def volumeClaim483 : Prop :=
  Bench.unique (presented pairs) clean

-- VolumeII.Bench3.forcedPairs
def volumeClaim484 : Prop :=
  necessary (presented pairs) essentials = true

-- VolumeII.Bench3.completePlan
def volumeClaim485 : Prop :=
  fits tree first second = true

end VolumeII.Bench3

-- VolumeII/Verify4.lean
namespace VolumeII.Bench4
open Bench Sample4 Questions

-- VolumeII.Bench4.source
def volumeClaim486 : Prop :=
  families 4 = (first,second)

-- VolumeII.Bench4.setup
def volumeClaim487 : Prop :=
  (Panel.queries 4).length = 38 ∧ columns 4 = clean ∧
    essentials.map Prod.fst = clean ∧ clean.toFinset.card = 20 ∧
    pairs.length = 989

-- VolumeII.Bench4.depth
def volumeClaim488 : Prop :=
  legal 38 tree 13 = true ∧ leaves tree = pairs.length

-- VolumeII.Bench4.instancePart0
def volumeClaim489 : Prop :=
  witnesses ((pairs.drop 0).take 110) first second = true

-- VolumeII.Bench4.instancePart1
def volumeClaim490 : Prop :=
  witnesses ((pairs.drop 110).take 110) first second = true

-- VolumeII.Bench4.instancePart2
def volumeClaim491 : Prop :=
  witnesses ((pairs.drop 220).take 110) first second = true

-- VolumeII.Bench4.instancePart3
def volumeClaim492 : Prop :=
  witnesses ((pairs.drop 330).take 110) first second = true

-- VolumeII.Bench4.instancePart4
def volumeClaim493 : Prop :=
  witnesses ((pairs.drop 440).take 110) first second = true

-- VolumeII.Bench4.instancePart5
def volumeClaim494 : Prop :=
  witnesses ((pairs.drop 550).take 110) first second = true

-- VolumeII.Bench4.instancePart6
def volumeClaim495 : Prop :=
  witnesses ((pairs.drop 660).take 110) first second = true

-- VolumeII.Bench4.instancePart7
def volumeClaim496 : Prop :=
  witnesses ((pairs.drop 770).take 110) first second = true

-- VolumeII.Bench4.instancePart8
def volumeClaim497 : Prop :=
  witnesses ((pairs.drop 880).take 110) first second = true

-- VolumeII.Bench4.instances
def volumeClaim498 : Prop :=
  witnesses pairs first second = true

-- VolumeII.Bench4.separate
def volumeClaim499 : Prop :=
  Bench.unique (presented pairs) clean

-- VolumeII.Bench4.forcedPairs
def volumeClaim500 : Prop :=
  necessary (presented pairs) essentials = true

-- VolumeII.Bench4.hard
def volumeClaim501 : Prop :=
  truth ∈ presented pairs ∧ others ⊆ presented pairs ∧ truth ∉ others ∧
    others.toFinset.card = 13 ∧ ∀ i : Fin 38,
    (others.toFinset.filter fun x => bit 38 i x ≠ bit 38 i truth).card ≤ 1

-- VolumeII.Bench4.part0
def volumeClaim502 : Prop :=
  fits tree ((first.drop 0).take 7) second = true

-- VolumeII.Bench4.part1
def volumeClaim503 : Prop :=
  fits tree ((first.drop 7).take 7) second = true

-- VolumeII.Bench4.part2
def volumeClaim504 : Prop :=
  fits tree ((first.drop 14).take 7) second = true

-- VolumeII.Bench4.part3
def volumeClaim505 : Prop :=
  fits tree ((first.drop 21).take 7) second = true

-- VolumeII.Bench4.part4
def volumeClaim506 : Prop :=
  fits tree ((first.drop 28).take 7) second = true

-- VolumeII.Bench4.part5
def volumeClaim507 : Prop :=
  fits tree ((first.drop 35).take 7) second = true

-- VolumeII.Bench4.part6
def volumeClaim508 : Prop :=
  fits tree ((first.drop 42).take 7) second = true

-- VolumeII.Bench4.part7
def volumeClaim509 : Prop :=
  fits tree ((first.drop 49).take 7) second = true

-- VolumeII.Bench4.part8
def volumeClaim510 : Prop :=
  fits tree ((first.drop 56).take 7) second = true

-- VolumeII.Bench4.part9
def volumeClaim511 : Prop :=
  fits tree ((first.drop 63).take 7) second = true

-- VolumeII.Bench4.part10
def volumeClaim512 : Prop :=
  fits tree ((first.drop 70).take 7) second = true

-- VolumeII.Bench4.part11
def volumeClaim513 : Prop :=
  fits tree ((first.drop 77).take 7) second = true

-- VolumeII.Bench4.part12
def volumeClaim514 : Prop :=
  fits tree ((first.drop 84).take 7) second = true

-- VolumeII.Bench4.part13
def volumeClaim515 : Prop :=
  fits tree ((first.drop 91).take 7) second = true

-- VolumeII.Bench4.part14
def volumeClaim516 : Prop :=
  fits tree ((first.drop 98).take 7) second = true

-- VolumeII.Bench4.part15
def volumeClaim517 : Prop :=
  fits tree ((first.drop 105).take 7) second = true

-- VolumeII.Bench4.part16
def volumeClaim518 : Prop :=
  fits tree ((first.drop 112).take 7) second = true

-- VolumeII.Bench4.part17
def volumeClaim519 : Prop :=
  fits tree ((first.drop 119).take 7) second = true

-- VolumeII.Bench4.part18
def volumeClaim520 : Prop :=
  fits tree ((first.drop 126).take 7) second = true

-- VolumeII.Bench4.part19
def volumeClaim521 : Prop :=
  fits tree ((first.drop 133).take 7) second = true

-- VolumeII.Bench4.part20
def volumeClaim522 : Prop :=
  fits tree ((first.drop 140).take 7) second = true

-- VolumeII.Bench4.part21
def volumeClaim523 : Prop :=
  fits tree ((first.drop 147).take 7) second = true

-- VolumeII.Bench4.part22
def volumeClaim524 : Prop :=
  fits tree ((first.drop 154).take 7) second = true

-- VolumeII.Bench4.part23
def volumeClaim525 : Prop :=
  fits tree ((first.drop 161).take 7) second = true

-- VolumeII.Bench4.completePlan
def volumeClaim526 : Prop :=
  fits tree first second = true

end VolumeII.Bench4

-- VolumeII/Waiting.lean
namespace VolumeII.Network
open Plant Cuts Finset

-- VolumeII.Network.realizes
def volumeClaim527 : Prop :=
  ∀ (t : T) (u : Schedule),
    phases t (slow t u) = u

-- VolumeII.Network.actual
def volumeClaim528 : Prop :=
  ∀ (t : T) (u : Schedule) (z w : State),
    recordEq z w 78 (slow t u) ↔ Trial t z w u

-- VolumeII.Network.dominate
def volumeClaim529 : Prop :=
  ∀ (t : T) (g : Gaps) (tailTime : ℕ) (z w : State) (h : Trial t z w (phases t g)),
    recordEq z w tailTime g

-- VolumeII.Network.wait_optimal
def volumeClaim530 : Prop :=
  ∀ (u : Schedule),
    CanRecover u ↔ separates u

-- VolumeII.Network.trajectory_code
def volumeClaim531 : Prop :=
  ∀ (u : Schedule) (t : T) (z w : State),
    code t (profile u) z = code t (profile u) w ↔ Trial t z w u

-- VolumeII.Network.phase_price
def volumeClaim532 : Prop :=
  ∀ (u : Schedule) (n : ℕ),
    (∃ enc : State → (Fin n → T), ∀ z w, enc z = enc w → Trial 0 z w u) ↔
    79 + (∑ j, min 2 (profile u j).card) ≤ n

-- VolumeII.Network.motion_with_free_waits
def volumeClaim533 : Prop :=
  ∀ (z : ℕ) (hz : z ≤ 5),
    IsLeast {n | ∃ w : Cuts.Plan, w.length = n ∧
      ∀ h, allowed z w h → CanRecover (execute h)} (price z)

end VolumeII.Network

-- VolumeII/Wiring.lean
namespace VolumeII.Cases

-- VolumeII.Cases.wiring
def volumeClaim534 : Prop :=
  wiringTest = true

-- VolumeII.Cases.roster_witnesses
def volumeClaim535 : Prop :=
  messages = true

end VolumeII.Cases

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
