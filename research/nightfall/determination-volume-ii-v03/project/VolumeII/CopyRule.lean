import VolumeII.Supply
import VolumeII.Base

/-! Volume II, pp. 14–15 and 27. A prospective rule for mission risks.
The two cooling parameters vary independently. The finite checks identify
the latent coordinates, prior, channels and scores, and count the panels.
The risk identities below do not require the revised table. -/
namespace VolumeII.CopyRule
open Finset

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

/-- u stores the four relative signs for G, F, S and T. h is the ambient
sign. z is the relative cooling sign. At negative h all six signs flip. -/
def state (u : Fin 16) (h z : Bool) : ℕ :=
  let x := 1 + 2 * (u.val % 2) + (if z then 4 else 0) + 8 * (u.val / 2)
  if h then x else 63 - x

def worlds : List ℕ := (List.finRange 16).flatMap fun u =>
  [state u true true, state u true false, state u false true, state u false false]

theorem exhaustive : worlds.Nodup ∧ worlds.toFinset = Supply.masks.toFinset := by
  decide +kernel

def spin (b : Bool) : ℚ := if b then 1 else -1

def baseMass (u : Fin 16) : ℚ :=
  let z := fun i => spin (u.val.testBit i)
  (2 + z 0) * (3 + z 1) * (3 + 2 * z 2) * (2 + z 3) / 576

def corr (v : ℕ) : ℚ := if v == 3 then 2/3 else 3/4

def rate (v i : ℕ) : ℚ :=
  ((Supply.channel v i).1 : ℚ) / (Supply.channel v i).2

def priorScale (v : ℕ) : ℚ := if v == 3 then 6912 else 9216

theorem input_prior : ∀ (v : Fin 4) (u : Fin 16) (h z : Bool),
    (Supply.prior v.val (state u h z) : ℚ) / priorScale v.val =
      baseMass u * (1/2) * ((1 + corr v.val * spin z)/2) := by
  decide +kernel

theorem input_channels : ∀ (v : Fin 4) (i : Fin 6),
    rate v.val i.val =
      if i.val = 2 then (if v.val < 2 then 3/4 else 1/2) else rate 0 i.val := by
  decide +kernel

theorem input_signs : ∀ (u : Fin 16) (h z : Bool),
    (Supply.sign (state u h z) 0 : ℚ) = spin h ∧
    (Supply.sign (state u h z) 2 : ℚ) = spin h * spin z ∧
    (Supply.scores (state u h z)).2 = (Supply.scores (state u true true)).2 ∧
    ∀ i : Fin 6, i.val ≠ 2 →
      Supply.sign (state u h z) i.val = Supply.sign (state u h true) i.val := by
  decide +kernel

/-- false denotes thermal and true denotes continuity. -/
def target (co : Bool) (u : Fin 16) (h z : Bool) : ℚ :=
  if co then ((Supply.scores (state u true true)).2 : ℚ) / 8
  else ((Supply.scores (state u h z)).1 : ℚ) / 7

def sensor (s y i : ℕ) (r x : ℚ) : ℚ :=
  if s.testBit i then (1 + r * x * spin (y.testBit i)) / 2 else 1

def leaves (s y : ℕ) (u : Fin 16) (h : Bool) : ℚ :=
  let a := fun i => sensor s y i (rate 0 i) (Supply.sign (state u h true) i)
  a 1 * a 3 * a 4 * a 5

def ambient (s y : ℕ) (h : Bool) : ℚ := sensor s y 0 (rate 0 0) (spin h)

def branch (t : ℚ) (f : Bool → ℚ) : ℚ :=
  (1+t)/2 * f true + (1-t)/2 * f false

theorem branch_const (t a : ℚ) : branch t (fun _ => a) = a := by
  unfold branch
  ring

/-- Joint expectation of a score function times the transcript indicator.
t is the physical correlation and r is the cooling-channel mean. -/
def moment (t r : ℚ) (s y : ℕ) (co : Bool) (g : ℚ → ℚ) : ℚ :=
  ∑ u : Fin 16, baseMass u * branch 0 (fun h =>
    ambient s y h * leaves s y u h * branch t (fun z =>
      sensor s y 2 r (spin h * spin z) * g (target co u h z)))

def replies (s : ℕ) : Finset ℕ := (Supply.masks.filter (Supply.contains s)).toFinset

def residual (m b c : ℚ) : ℚ := c - b^2/m

def risk (t r : ℚ) (s : ℕ) (co : Bool) : ℚ :=
  ∑ y ∈ replies s, residual (moment t r s y co (fun _ => 1))
    (moment t r s y co id) (moment t r s y co (fun x => x^2))

theorem omit_sensor (t r r' : ℚ) (s : ℕ) (co : Bool) (no : s.testBit 2 = false) :
    risk t r s co = risk t r' s co := by
  simp only [risk, moment, sensor, no, Bool.false_eq_true, ite_false]

theorem omit_leaf (t r t' r' : ℚ) (s y : ℕ) (g : ℚ → ℚ) (no : s.testBit 2 = false) :
    moment t r s y true g = moment t' r' s y true g := by
  simp only [moment, sensor, no, Bool.false_eq_true, ite_false, one_mul,
    target, ite_true, branch_const]

theorem omit_continuity (t r t' r' : ℚ) (s : ℕ) (no : s.testBit 2 = false) :
    risk t r s true = risk t' r' s true := by
  unfold risk
  apply sum_congr rfl
  intro y _
  rw [omit_leaf t r t' r' s y (fun _ => 1) no, omit_leaf t r t' r' s y id no,
    omit_leaf t r t' r' s y (fun x => x^2) no]

def baseline (g : ℚ → ℚ) : ℚ :=
  ∑ u : Fin 16, baseMass u * g (target true u true true)

def reading (t r : ℚ) (s y : ℕ) : ℚ :=
  branch 0 (fun h => ambient s y h * branch t (fun z =>
    sensor s y 2 r (spin h * spin z)))

theorem isolated (s y : ℕ) (u : Fin 16) (h : Bool) (small : s = 4 ∨ s = 5) :
    leaves s y u h = 1 := by
  have n : s.testBit 1 = false ∧ s.testBit 3 = false ∧
      s.testBit 4 = false ∧ s.testBit 5 = false := by
    rcases small with rfl|rfl <;> decide
  simp [leaves, sensor, n.1, n.2.1, n.2.2.1, n.2.2.2]

theorem factor (t r : ℚ) (s y : ℕ) (g : ℚ → ℚ) (small : s = 4 ∨ s = 5) :
    moment t r s y true g = reading t r s y * baseline g := by
  unfold moment baseline
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [fun h => isolated s y u h small, mul_one, target, ite_true]
  unfold reading branch
  ring

theorem reading_sum (t r : ℚ) (s : ℕ) (small : s = 4 ∨ s = 5) :
    ∑ y ∈ replies s, reading t r s y = 1 := by
  have a : (0:ℕ).testBit 0 = false := by decide
  have b : (0:ℕ).testBit 2 = false := by decide
  have c : (1:ℕ).testBit 0 = true := by decide
  have d : (1:ℕ).testBit 2 = false := by decide
  have e : (4:ℕ).testBit 0 = false := by decide
  have f : (4:ℕ).testBit 2 = true := by decide
  have g : (5:ℕ).testBit 0 = true := by decide
  have k : (5:ℕ).testBit 2 = true := by decide
  rcases small with rfl|rfl
  · rw [show replies 4 = {0,4} by decide +kernel]
    simp [reading, branch, ambient, sensor, a, b, e, f, spin] <;> ring
  · rw [show replies 5 = {0,1,4,5} by decide +kernel]
    simp [reading, branch, ambient, sensor, a, b, c, d, e, f, g, k, spin] <;> ring

theorem scale_residual (w m b c : ℚ) :
    residual (w*m) (w*b) (w*c) = w * residual m b c := by
  by_cases hw : w = 0
  · simp [hw, residual]
  by_cases hm : m = 0
  · simp [hm, residual]
  unfold residual
  field_simp
  <;> ring

def unconditional : ℚ :=
  residual (baseline (fun _ => 1)) (baseline id) (baseline (fun x => x^2))

theorem unconditional_value : baseline (fun _ => 1) = 1 ∧ unconditional = 221/576 := by
  decide +kernel

theorem independent (t r : ℚ) (s : ℕ) (small : s = 4 ∨ s = 5) :
    risk t r s true = unconditional := by
  calc
    _ = ∑ y ∈ replies s, reading t r s y * unconditional := by
      unfold risk unconditional
      apply sum_congr rfl
      intro y _
      rw [factor t r s y (fun _ => 1) small, factor t r s y id small,
        factor t r s y (fun x => x^2) small, scale_residual]
    _ = _ := by rw [← sum_mul, reading_sum t r s small, one_mul]

def reusable (s : ℕ) : Bool := !s.testBit 2 || s == 4 || s == 5

theorem continuity_copy (t r t' r' : ℚ) (s : ℕ) (ok : reusable s = true) :
    risk t r s true = risk t' r' s true := by
  have cases' : s.testBit 2 = false ∨ s = 4 ∨ s = 5 := by
    simpa [reusable, or_assoc] using ok
  rcases cases' with no|small
  · exact omit_continuity t r t' r' s no
  · exact (independent t r s small).trans (independent t' r' s small).symm

/-- An entry can be selected before evaluating its revised risk. -/
def keep : ℕ → ℕ → Bool → Bool
  | 1, _, _ => true
  | 2, s, false => !s.testBit 2
  | 2, s, true => reusable s
  | 3, s, true => reusable s
  | _, _, _ => false

def entry (v s : ℕ) (co : Bool) : ℚ := risk (corr v) (rate v 2) s co

theorem prospective (v s : ℕ) (co : Bool) (step : v = 1 ∨ v = 2 ∨ v = 3)
    (ok : keep v s co = true) : entry v s co = entry (v-1) s co := by
  rcases step with rfl|rfl|rfl
  · rfl
  · cases co with
    | false =>
      have no : s.testBit 2 = false := by simpa [keep] using ok
      exact omit_sensor (corr 2) (rate 2 2) (rate 1 2) s false no
    | true => exact continuity_copy (corr 2) (rate 2 2) (corr 1) (rate 1 2) s ok
  · cases co with
    | false => exact (Bool.false_ne_true ok).elim
    | true => exact continuity_copy (corr 3) (rate 3 2) (corr 2) (rate 2 2) s ok

def pool : List ℕ := Supply.panels 63 3

def flagged (v s : ℕ) : Bool := v == 3 || (v == 2 && s.testBit 2)

def flags (v : ℕ) : ℕ := 2 * (pool.filter (flagged v)).length

def copies (v : ℕ) : ℕ :=
  (pool.filter (fun s => keep v s false)).length + (pool.filter (fun s => keep v s true)).length

theorem panel_counts :
    pool.Nodup ∧ pool.length = 42 ∧
    (pool.filter (fun s => s.testBit 2)).length = 16 ∧
    (pool.filter (fun s => !s.testBit 2)).length = 26 ∧
    (pool.filter reusable).length = 28 ∧
    (flags 1, flags 2, flags 3) = (0,32,84) ∧
    (copies 1, copies 2, copies 3) = (84,54,28) := by
  decide +kernel

end VolumeII.CopyRule
