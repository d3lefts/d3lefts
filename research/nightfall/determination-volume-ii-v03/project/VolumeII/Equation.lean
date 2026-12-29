import VolumeII.Reduction
import VolumeII.Elimination
namespace VolumeII.Packed
open Plant Deadline Arrival Finset
open Cases (Row add Word)

def form (h : Pattern) (j : ℕ) : ℕ → Row
  | 0 => unit (2*j)
  | t+1 =>
    let r := form h j t
    add (if h t (j:J) then r.swap else r) (unit (2*j+1))

def line (h : Pattern) (q : ℕ) : ℕ → Row
  | 0 => (0,0)
  | j+1 =>
    let r := line h q j
    if h (q-j) (j:J) then add r (form h j (q-j)) else r

def equations (h : Pattern) (n : ℕ) :=
  (List.range (n-78)).map fun k => line h (78+k) 78

theorem forms_correct (h : Pattern) (v : Input) (j : ℕ) (b : j < 78) (t : ℕ) :
    means v (form h j t) (homogeneous h v (j:J) t) := by
  induction t with
  | zero => exact (basis v b).1
  | succ t ih =>
    rw [form,homogeneous]
    cases e : h t (j:J)
    · exact ih.plus (basis v b).2
    · exact ih.neg.plus (basis v b).2

theorem line_correct (h : Pattern) (v : Input) (q d : ℕ) (b : d ≤ 78) :
    means v (line h q d) (sumTo (impulse h v) q d) := by
  induction d with
  | zero => simpa [sumTo,line] using zero v
  | succ j ih =>
    have t := ih (by omega)
    unfold sumTo at t ⊢
    rw [line,sum_range_succ]
    unfold impulse at t ⊢
    split
    · exact t.plus (forms_correct h v j (by omega) (q-j))
    · rwa [add_zero]

theorem sound (h : Pattern) (n : ℕ) (bound : 78 ≤ n) (pass : finish (equations h n)) :
    lossless h n := by
  rw [reduction _ _ bound]
  intro x y e
  refine finish_sound ?_ pass
  intro r m
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
  have a := line_correct h x (78+j) 78 le_rfl
  have c := line_correct h y (78+j) 78 le_rfl
  have endt := List.mem_range.mp k
  have f := e (78+j) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have len : width (78+j) = 78 := min_eq_left (by omega)
  unfold K at f
  rw [len] at f
  exact ⟨a.1,a.2.trans (f.trans c.2.symm)⟩

def scheduled (w : Word) : Plan := fun i =>
  ((w.filter fun a => a.2 == i.val+1).map Prod.fst).toFinset
def survivors (m : ℕ) : Parity.Mask := univ.filter (fun i => m.testBit i.val)

def matrix (h : Pattern) (n : ℕ) := Array.ofFn fun t : Fin n => Array.ofFn fun j : Fin 78 => h t.val j

@[noinline] def table (h : Pattern) (n : ℕ) (a : Array (Array Bool)) : Pattern :=
  fun t j => if t < n then a[t]![j.val]! else h t j

theorem table_eq (h : Pattern) (n : ℕ) : table h n (matrix h n) = h := by
  funext t j
  unfold table matrix
  have e : Fin.val (n:=78) j < 78 := j.val_lt
  change (if t < n then (Array.ofFn fun t : Fin n => Array.ofFn fun j : Fin 78 => h t.val j)[t]![Fin.val (n:=78) j]! else h t j) = _
  by_cases q : t < n <;> simp [q,getElem!_pos,e]
  rfl

def sparse (w : Word) (s : Parity.Mask) (n : ℕ) := Array.ofFn fun t : Fin n =>
  if w.any (fun a => a.1 == t.val) then
    Array.ofFn fun j : Fin 78 => mask (scheduled w) s t.val j
  else Array.ofFn fun _ : Fin 78 => false

theorem sparse_eq (w : Word) (s : Parity.Mask) (n : ℕ) :
    sparse w s n = matrix (mask (scheduled w) s) n := by
  unfold sparse matrix
  apply congrArg (Array.ofFn (n:=n) (α:=Array Bool))
  funext t
  split
  · rfl
  next no =>
    apply congrArg (Array.ofFn (n:=78) (α:=Bool))
    funext j
    have never (i : Parity.Label) : t.val ∉ scheduled w i := by
      intro h
      obtain ⟨a,m,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact no (List.any_eq_true.mpr ⟨a,(List.mem_filter.mp m).1,beq_iff_eq.mpr e⟩)
    have eq : (∑ i ∈ s, coeff (scheduled w) (Network.contacts j) t.val i) = 0 := by
      apply sum_eq_zero
      intro i _
      simp only [coeff,never,and_false,ite_false]
    unfold mask
    rw [eq]
    rfl

def check (n : ℕ) (w : Word) (s : Parity.Mask) :=
  let h := mask (scheduled w) s
  finish (equations (table h n (sparse w s n)) n)
theorem check_sound (n : ℕ) (w : Word) (s : Parity.Mask) (b : 78 ≤ n)
    (ok : check n w s) : lossless (mask (scheduled w) s) n := by
  simp only [check] at ok
  rw [sparse_eq,table_eq] at ok
  exact sound _ _ b ok
end VolumeII.Packed
