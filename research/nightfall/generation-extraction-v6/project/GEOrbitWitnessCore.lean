import GEOrbitWitnessData
import GEOrbitTable

/-! Soundness of a rank certificate by local involutive orbit generators.
The rank reachability recursion is exactly the padded XOR-sum ball; no
numerical rank approximation or solver is used. -/
namespace Nightfall.GEv6
open Finset

def pureBV : Finset (BitVec 16) := pureMasks.image (BitVec.ofNat 16)

def rankReach {n : ℕ} (P : Finset (BitVec n)) : ℕ → BitVec n → Prop
  | 0, x => x = 0
  | k+1, x => rankReach P k x ∨ ∃ p ∈ P, rankReach P k (x ^^^ p)

theorem rankReach_mono_step {n : ℕ} (P : Finset (BitVec n)) (k : ℕ) (x : BitVec n) :
    rankReach P k x → rankReach P (k+1) x := fun h => Or.inl h

theorem rankReach_mono {n : ℕ} (P : Finset (BitVec n)) (a b : ℕ) (x : BitVec n)
    (hab : a ≤ b) (hx : rankReach P a x) : rankReach P b x := by
  induction b, hab using Nat.le_induction with
  | base => exact hx
  | succ b hab ih => exact rankReach_mono_step P b x ih

/-- Linear involutions preserving the actual pure generators preserve
the actual rank ball, not merely its table label. -/
theorem rankReach_map {n : ℕ} (P : Finset (BitVec n)) (f : BitVec n → BitVec n)
    (hzero : f 0 = 0) (hxor : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hP : ∀ p ∈ P, f p ∈ P) :
    ∀ k x, rankReach P k x → rankReach P k (f x) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    change x = 0 at hx
    change f x = 0
    rw [hx,hzero]
  | succ k ih =>
    intro x hx
    change rankReach P k x ∨ ∃ p ∈ P, rankReach P k (x ^^^ p) at hx
    rcases hx with hx | ⟨p,hp,hx⟩
    · exact Or.inl (ih x hx)
    · refine Or.inr ⟨f p,hP p hp,?_⟩
      rw [← hxor]
      exact ih _ hx

theorem rankReach_map_iff {n : ℕ} (P : Finset (BitVec n)) (f : BitVec n → BitVec n)
    (hzero : f 0 = 0) (hxor : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hinv : Function.Involutive f) (hP : ∀ p ∈ P, f p ∈ P) (k : ℕ) (x : BitVec n) :
    rankReach P k x ↔ rankReach P k (f x) := by
  constructor
  · exact rankReach_map P f hzero hxor hP k x
  · intro h
    have h' := rankReach_map P f hzero hxor hP k (f x) h
    rwa [hinv x] at h'

/-- A decreasing parent table transports any generator-invariant
predicate to the indicated representative. This is the checker soundness
lemma for the complete orbit realization. -/
theorem orbit_parent_transport {V : Type*} (label distance parent : V → ℕ)
    (rep : ℕ → V) (gen : ℕ → V → V)
    (hroot : ∀ x, distance x = 0 → x = rep (label x))
    (hparent : ∀ x, 0 < distance x →
      parent x < 11 ∧ label (gen (parent x) x) = label x ∧
        distance (gen (parent x) x) < distance x)
    (P : V → Prop) (hP : ∀ g < 11, ∀ x, P x ↔ P (gen g x)) :
    ∀ x, P x ↔ P (rep (label x)) := by
  have H : ∀ d : ℕ, ∀ x : V, distance x = d → (P x ↔ P (rep (label x))) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hx
      by_cases hz : d = 0
      · have he := hroot x (hx.trans hz)
        exact Iff.of_eq (congrArg P he)
      · have hp := hparent x (by omega)
        have ht := ih (distance (gen (parent x) x)) (by omega) _ rfl
        rw [hp.2.1] at ht
        exact (hP (parent x) hp.1 x).trans ht
  intro x
  exact H (distance x) x rfl

/-- General rank certificate: edge-Lipschitz lower bound and a strictly
decreasing rank predecessor at each nonzero label suffice for exact
rank reachability. -/
theorem rank_certificate_exact {n : ℕ} (P : Finset (BitVec n))
    (r : BitVec n → ℕ) (h0 : r 0 = 0)
    (hz : ∀ x, r x = 0 → x = 0)
    (hstep : ∀ x p, p ∈ P → r (x ^^^ p) ≤ r x + 1)
    (hprev : ∀ x, 0 < r x → ∃ p ∈ P, r (x ^^^ p) < r x) :
    ∀ k x, rankReach P k x ↔ r x ≤ k := by
  intro k
  induction k with
  | zero =>
    intro x
    change x = 0 ↔ r x ≤ 0
    constructor
    · rintro rfl; rw [h0]
    · intro h; exact hz x (by omega)
  | succ k ih =>
    intro x
    change (rankReach P k x ∨ ∃ p ∈ P, rankReach P k (x ^^^ p)) ↔ r x ≤ k+1
    constructor
    · rintro (hx | ⟨p,hp,hx⟩)
      · have h := (ih x).mp hx
        omega
      · have h := (ih (x ^^^ p)).mp hx
        have h' := hstep (x ^^^ p) p hp
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h'
        omega
    · intro hx
      by_cases h : r x ≤ k
      · exact Or.inl ((ih x).mpr h)
      · obtain ⟨p,hp,hr⟩ := hprev x (by omega)
        exact Or.inr ⟨p,hp,(ih _).mpr (by omega)⟩

/-- XOR reachability is equivalent to the finite-set recurrence used in
the manuscript. -/
def bvRankBall {n : ℕ} (P : Finset (BitVec n)) : ℕ → Finset (BitVec n)
  | 0 => {0}
  | k+1 => bvRankBall P k ∪ ((bvRankBall P k).product P).image (fun p => p.1 ^^^ p.2)

theorem bv_rankBall_iff_reach {n : ℕ} (P : Finset (BitVec n)) (k : ℕ) (x : BitVec n) :
    x ∈ bvRankBall P k ↔ rankReach P k x := by
  induction k generalizing x with
  | zero => simp [bvRankBall,rankReach]
  | succ k ih =>
    rw [bvRankBall, Finset.mem_union]
    change (x ∈ bvRankBall P k ∨ x ∈ ((bvRankBall P k).product P).image
      (fun p => p.1 ^^^ p.2)) ↔ (rankReach P k x ∨ ∃ p ∈ P, rankReach P k (x ^^^ p))
    constructor
    · rintro (h | h)
      · exact Or.inl ((ih x).mp h)
      · obtain ⟨⟨y,p⟩,hmem,rfl⟩ := Finset.mem_image.mp h
        have hm := Finset.mem_product.mp hmem
        refine Or.inr ⟨p,hm.2,?_⟩
        rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
        exact (ih y).mp hm.1
    · rintro (h | ⟨p,hp,hx⟩)
      · exact Or.inl ((ih x).mpr h)
      · apply Or.inr
        refine Finset.mem_image.mpr ⟨(x ^^^ p,p),Finset.mk_mem_product ((ih _).mpr hx) hp,?_⟩
        rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

/-- The representative checks are cheap, independent of the all-mask
parent verification. Every rank step from a representative is bounded
and each positive representative has a rank-decreasing pure neighbor. -/
def repStepCheck (i : ℕ) : Bool :=
  (List.range 81).all (fun j =>
    decide (maskRank (orbitRepresentative i ^^^ BitVec.ofNat 16 (pureMask j)) ≤ orbitRank i + 1))

def repPrevCheck (i : ℕ) : Bool :=
  if orbitRank i = 0 then decide (orbitRepresentative i = 0)
  else (List.range 81).any (fun j =>
    decide (maskRank (orbitRepresentative i ^^^ BitVec.ofNat 16 (pureMask j)) < orbitRank i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem representative_step_checks :
    (List.range 30).all repStepCheck = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem representative_predecessor_checks :
    (List.range 30).all repPrevCheck = true := by decide

/- Pilot for kernel-only reflection; the full mask cover is split
into independently reducible block statements in GEOrbitAllChecks. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_block_zero : orbitBlockCheck 0 = true := by decide

end Nightfall.GEv6
