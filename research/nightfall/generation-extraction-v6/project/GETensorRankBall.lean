import GETensorAxisShadow

/-! Identification of the all-depth row-sum budget with the actual tensor
rank ball. A pure row is a product of nonzero binary two-coordinate
factors, and the three original labels exhaust those factors. -/
namespace Nightfall.GEv6.TensorAxis
open Finset

def ternaryFactor (i : Fin 3) (j : Fin 2) : ZMod 2 :=
  branch (if j = 0 then 1 else 0) (if j = 1 then 1 else 0) i

theorem ternary_factor_nonzero (i : Fin 3) : ternaryFactor i ≠ 0 := by
  fin_cases i
  · intro h
    have e := congrFun h (0 : Fin 2)
    change ternaryFactor (0 : Fin 3) 0 = 0 at e
    exact (by decide : ternaryFactor (0 : Fin 3) 0 ≠ 0) e
  · intro h
    have e := congrFun h (1 : Fin 2)
    change ternaryFactor (1 : Fin 3) 1 = 0 at e
    exact (by decide : ternaryFactor (1 : Fin 3) 1 ≠ 0) e
  · intro h
    have e := congrFun h (0 : Fin 2)
    change ternaryFactor (2 : Fin 3) 0 = 0 at e
    exact (by decide : ternaryFactor (2 : Fin 3) 0 ≠ 0) e

theorem all_nonzero_binary_factors (f : Fin 2 → ZMod 2) (hf : f ≠ 0) :
    ∃ i : Fin 3, ternaryFactor i = f := by
  have h (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h (f 0) with h0 | h0 <;> rcases h (f 1) with h1 | h1
  · exfalso
    apply hf
    funext j
    fin_cases j <;> first | exact h0 | exact h1
  · refine ⟨1, ?_⟩
    funext j
    fin_cases j
    · exact (by decide : ternaryFactor 1 0 = 0).trans h0.symm
    · exact (by decide : ternaryFactor 1 1 = 1).trans h1.symm
  · refine ⟨0, ?_⟩
    funext j
    fin_cases j
    · exact (by decide : ternaryFactor 0 0 = 1).trans h0.symm
    · exact (by decide : ternaryFactor 0 1 = 0).trans h1.symm
  · refine ⟨2, ?_⟩
    funext j
    fin_cases j
    · exact (by decide : ternaryFactor 2 0 = 1).trans h0.symm
    · exact (by decide : ternaryFactor 2 1 = 1).trans h1.symm

def tensorCoefficient : (L : ℕ) → Sites L → BasisSites L → ZMod 2
  | 0, _, _ => 1
  | L+1, (i,x), (j,y) => ternaryFactor i j * tensorCoefficient L x y

def PureCoefficient : (L : ℕ) → (BasisSites L → ZMod 2) → Prop
  | 0, f => ∀ x, f x = 1
  | L+1, f => ∃ a : Fin 2 → ZMod 2, a ≠ 0 ∧
      ∃ b : BasisSites L → ZMod 2, PureCoefficient L b ∧
        ∀ j y, f (j,y) = a j * b y

theorem pure_coefficient_iff_original_row (L : ℕ) (f : BasisSites L → ZMod 2) :
    PureCoefficient L f ↔ ∃ x : Sites L, tensorCoefficient L x = f := by
  induction L with
  | zero =>
    constructor
    · intro h
      exact ⟨PUnit.unit,funext fun y => (h y).symm⟩
    · rintro ⟨x,rfl⟩
      intro y
      rfl
  | succ L ih =>
    change (∃ a : Fin 2 → ZMod 2, a ≠ 0 ∧
      ∃ b : BasisSites L → ZMod 2, PureCoefficient L b ∧
        ∀ (j : Fin 2) (y : BasisSites L), f (j,y) = a j * b y) ↔ _
    constructor
    · rintro ⟨a,ha,b,hb,hf⟩
      obtain ⟨i,rfl⟩ := all_nonzero_binary_factors a ha
      obtain ⟨x,rfl⟩ := (ih b).mp hb
      refine ⟨(i,x), ?_⟩
      funext z
      change Fin 2 × BasisSites L at z
      obtain ⟨j,y⟩ := z
      exact (hf j y).symm
    · rintro ⟨x,rfl⟩
      change Fin 3 × Sites L at x
      obtain ⟨i,x⟩ := x
      exact ⟨ternaryFactor i,ternary_factor_nonzero i,tensorCoefficient L x,
        (ih _).mpr ⟨x,rfl⟩,fun _ _ => rfl⟩

def rowSum (L : ℕ) (is : List (Sites L)) : BasisSites L → ZMod 2 :=
  (is.map (tensorCoefficient L)).sum

def InTensorRankBall (L k : ℕ) (f : BasisSites L → ZMod 2) : Prop :=
  ∃ cs : List (BasisSites L → ZMod 2), cs.length ≤ k ∧
    (∀ c ∈ cs, PureCoefficient L c) ∧ cs.sum = f

theorem tensor_rank_ball_iff_short_row_sum (L k : ℕ) (f : BasisSites L → ZMod 2) :
    InTensorRankBall L k f ↔ ∃ is : List (Sites L), is.length ≤ k ∧ rowSum L is = f := by
  constructor
  · rintro ⟨cs,hk,hp,rfl⟩
    have hh (ds : List (BasisSites L → ZMod 2))
        (hd : ∀ c ∈ ds, PureCoefficient L c) :
        ∃ is : List (Sites L), is.map (tensorCoefficient L) = ds := by
      induction ds with
      | nil => exact ⟨[],rfl⟩
      | cons d ds ih =>
        obtain ⟨x,hx⟩ := (pure_coefficient_iff_original_row L d).mp (hd d (by simp))
        obtain ⟨is,his⟩ := ih (fun c hc => hd c (List.mem_cons_of_mem d hc))
        exact ⟨x::is, by simp [hx,his]⟩
    obtain ⟨is,his⟩ := hh cs hp
    have hlen := congrArg List.length his
    simp only [List.length_map] at hlen
    exact ⟨is,hlen ▸ hk,congrArg List.sum his⟩
  · rintro ⟨is,hk,rfl⟩
    refine ⟨is.map (tensorCoefficient L),by simpa using hk,?_,rfl⟩
    intro c hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    exact (pure_coefficient_iff_original_row L _).mpr ⟨x,rfl⟩

theorem tensor_evaluate_is_pairing (L : ℕ) (q : BasisSites L → ZMod 2) (x : Sites L) :
    evaluate L q x = ∑ y, q y * tensorCoefficient L x y := by
  induction L with
  | zero =>
    change PUnit → ZMod 2 at q
    change PUnit at x
    change q x = ∑ y : PUnit, q y * 1
    have hunit : (Finset.univ : Finset PUnit) = {PUnit.unit} := by
      ext y
      cases y
      simp
    rw [hunit,Finset.sum_singleton,mul_one]
    exact congrArg q (Subsingleton.elim x PUnit.unit)
  | succ L ih =>
    change Fin 3 × Sites L at x
    obtain ⟨i,x⟩ := x
    change branch (evaluate L (fun y => q (0,y)) x) (evaluate L (fun y => q (1,y)) x) i =
      ∑ y : (Fin 2 × BasisSites L), q y * (ternaryFactor i y.1 * tensorCoefficient L x y.2)
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, ih, ih]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10' : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    fin_cases i
    · simp [ternaryFactor,branch,h10]
    · simp [ternaryFactor,branch,h10',h01]
    · simp [ternaryFactor,branch,h20,h21,h10,h01]

end Nightfall.GEv6.TensorAxis
