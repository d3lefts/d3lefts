import GSPManuscriptScalarEndpoints
import Mathlib.Data.Nat.Log

namespace Nightfall.GSP.Digital
open scoped BigOperators
noncomputable section

/-- Finite Boolean circuits, with constants and the ordinary
NOT/AND/OR gates. This syntax has no oracle or abstract function gate. -/
inductive Circuit (n : ℕ)
  | const (b : Bool)
  | input (i : Fin n)
  | neg (c : Circuit n)
  | conj (c d : Circuit n)
  | disj (c d : Circuit n)

def eval {n : ℕ} (x : Fin n→Bool) : Circuit n→Bool
  | .const b => b
  | .input i => x i
  | .neg c => !(eval x c)
  | .conj c d => eval x c && eval x d
  | .disj c d => eval x c || eval x d

def literal {n : ℕ} (v : Fin n→Bool) (i : Fin n) : Circuit n :=
  if v i then .input i else .neg (.input i)

def cube {n : ℕ} (v : Fin n→Bool) : List (Fin n)→Circuit n
  | [] => .const true
  | i::l => .conj (literal v i) (cube v l)

theorem literal_matches {n : ℕ} (v x : Fin n→Bool) (i : Fin n) :
    eval x (literal v i)=true ↔ x i=v i := by
  unfold literal
  cases hv : v i <;> cases hx : x i <;> simp [eval,hv,hx]

theorem cube_matches {n : ℕ} (v x : Fin n→Bool) (l : List (Fin n)) :
    eval x (cube v l)=true ↔ ∀ i∈l,x i=v i := by
  induction l with
  | nil => simp [cube,eval]
  | cons i l ih =>
    simp only [cube,eval,Bool.and_eq_true,literal_matches,ih,List.mem_cons]
    constructor
    · rintro ⟨h,hs⟩ j (hj|hj)
      · subst j; exact h
      · exact hs j hj
    · intro h
      exact ⟨h i (Or.inl rfl),fun j hj=>h j (Or.inr hj)⟩

def recognize {n : ℕ} (v : Fin n→Bool) : Circuit n :=
  cube v (Finset.univ : Finset (Fin n)).toList

theorem recognize_matches {n : ℕ} (v x : Fin n→Bool) :
    eval x (recognize v)=true ↔ x=v := by
  rw [recognize,cube_matches]
  constructor
  · intro h
    funext i
    exact h i (by simp)
  · rintro rfl i _
    rfl

def unionCubes {n : ℕ} : List (Fin n→Bool)→Circuit n
  | [] => .const false
  | v::l => .disj (recognize v) (unionCubes l)

theorem union_matches {n : ℕ} (x : Fin n→Bool) (l : List (Fin n→Bool)) :
    eval x (unionCubes l)=true ↔ x∈l := by
  induction l with
  | nil => simp [unionCubes,eval]
  | cons v l ih =>
    simp only [unionCubes,eval,Bool.or_eq_true,recognize_matches,ih,List.mem_cons]

/-- Every finite truth table compiles to an explicit finite circuit
in the preceding primitive syntax, even for a zero-bit input. -/
theorem finite_truth_table {n : ℕ} (f : (Fin n→Bool)→Bool) :
    ∃ c : Circuit n,∀ x,eval x c=f x := by
  classical
  let l := ((Finset.univ : Finset (Fin n→Bool)).filter (fun x=>f x=true)).toList
  refine ⟨unionCubes l,?_⟩
  intro x
  have h : eval x (unionCubes l)=true ↔ f x=true := by
    rw [union_matches]
    simp [l]
  cases hx : eval x (unionCubes l) <;> cases hf : f x <;> simp [hx,hf] at h ⊢

/-- The exact minimum fixed-width representation of a finite register,
including singleton (zero-bit) registers. -/
theorem binary_register_minimum (S : Type) [Fintype S] (n : ℕ) :
    (∃ e : S→Fin n→Bool,Function.Injective e) ↔
      Nat.clog 2 (Fintype.card S)≤n := by
  rw [Nightfall.GSP.Scalar.signature_count,Nat.clog_le_iff_le_pow (by decide : 1<2)]
  simp

/-- Actual finite input/output map on minimum-width binary encodings.
Every output bit is computed by a circuit; no persistent microscopic
register or oracle is added. Invalid input encodings can be assigned
an arbitrary output. -/
theorem finite_digital_map (S T : Type) [Fintype S] [Fintype T] [Nonempty T]
    (f : S→T) :
    ∃ (e : S→Fin (Nat.clog 2 (Fintype.card S))→Bool)
      (d : T→Fin (Nat.clog 2 (Fintype.card T))→Bool)
      (c : Fin (Nat.clog 2 (Fintype.card T))→Circuit (Nat.clog 2 (Fintype.card S))),
      Function.Injective e ∧ Function.Injective d ∧
        ∀ s j,eval (e s) (c j)=d (f s) j := by
  classical
  obtain ⟨e,he⟩ := (binary_register_minimum S _).mpr le_rfl
  obtain ⟨d,hd⟩ := (binary_register_minimum T _).mpr le_rfl
  let extend (x : Fin (Nat.clog 2 (Fintype.card S))→Bool) : T :=
    if h : ∃ s,e s=x then f (Classical.choose h) else Classical.choice inferInstance
  have hfix (s : S) : extend (e s)=f s := by
    unfold extend
    rw [dif_pos (show ∃ u,e u=e s from ⟨s,rfl⟩)]
    apply congrArg f
    exact he (Classical.choose_spec (show ∃ u,e u=e s from ⟨s,rfl⟩))
  have htable : ∀ j : Fin (Nat.clog 2 (Fintype.card T)),
      ∃ c : Circuit (Nat.clog 2 (Fintype.card S)),∀ x,eval x c=d (extend x) j :=
    fun j=>finite_truth_table (fun x=>d (extend x) j)
  choose c hc using htable
  exact ⟨e,d,c,he,hd,fun s j=>by rw [hc,hfix]⟩

/-- Controller registers can all be stored at exactly the sum of
their individual minimum fixed widths. This does not count the
plant or any separately introduced persistent storage. -/
theorem controller_register_cost {I : Type} [Fintype I] (G : I→Type)
    [∀ i,Fintype (G i)] (b : I→ℕ) :
    (∃ e : (i : I)→G i→Fin (b i)→Bool,∀ i,Function.Injective (e i)) ↔
    ∀ i,Nat.clog 2 (Fintype.card (G i))≤b i := by
  constructor
  · rintro ⟨e,he⟩ i
    exact (binary_register_minimum (G i) (b i)).mp ⟨e i,he i⟩
  · intro h
    choose e he using (fun i=>(binary_register_minimum (G i) (b i)).mpr (h i))
    exact ⟨e,he⟩

end
end Nightfall.GSP.Digital
