import GSPAffineInformation
import Mathlib.Data.Fintype.Prod

namespace Nightfall.GSP.TensorMarginal
open scoped BigOperators
noncomputable section

abbrev F := ZMod 2

/-- Sites of the L-fold [3,2,2] product code, represented recursively. -/
def Site : ℕ→Type
  | 0 => Unit
  | n+1 => Fin 3 × Site n

instance siteFintype (n : ℕ) : Fintype (Site n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI : Fintype (Site n) := ih
    exact inferInstanceAs (Fintype (Fin 3 × Site n))

instance siteDecidableEq (n : ℕ) : DecidableEq (Site n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih =>
    letI : DecidableEq (Site n) := ih
    exact inferInstanceAs (DecidableEq (Fin 3 × Site n))

/-- Each slice is a word of the preceding product code, and every
line along the newly adjoined three-site factor has even parity. -/
def InCode : (n : ℕ)→(Site n→F)→Prop
  | 0,_ => True
  | n+1,x => (∀ i : Fin 3,InCode n (fun j=>x (i,j))) ∧
      ∀ j : Site n,∑ i : Fin 3,x (i,j)=0

theorem code_sub : ∀ n (x y : Site n→F),InCode n x→InCode n y→InCode n (x-y) := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro x y hx hy
    change (∀ i : Fin 3,InCode n (fun j=>(x-y) (i,j))) ∧
      ∀ j : Site n,∑ i : Fin 3,(x-y) (i,j)=0
    constructor
    · exact fun i=>ih _ _ (hx.1 i) (hy.1 i)
    · intro j
      change (∑ i : Fin 3, (x (i,j) - y (i,j))) = 0
      rw [Finset.sum_sub_distrib, hx.2 j, hy.2 j, sub_self]

def weight (n : ℕ) (x : Site n→F) : ℕ :=
  ∑ i,if x i=0 then 0 else 1

theorem weight_split (n : ℕ) (x : Site (n+1)→F) :
    weight (n+1) x=∑ i : Fin 3,weight n (fun j=>x (i,j)) := by
  unfold weight
  change (∑ p : Fin 3 × Site n,if x p=0 then (0:ℕ) else 1)=_
  rw [Fintype.sum_prod_type]

/-- The literal tensor-code distance lower bound. A nonzero line
forces at least two nonzero lower-dimensional slices, so the bound
doubles at each tensor factor. -/
theorem tensor_distance_lower :
    ∀ n (x : Site n→F),InCode n x→x≠0→2^n≤weight n x := by
  intro n
  induction n with
  | zero =>
    intro x hx hn
    have hh : x ()≠0 := by
      intro h
      apply hn
      funext j
      cases j
      exact h
    change 1≤∑ j : Unit,if x j=0 then (0:ℕ) else 1
    simp [hh]
  | succ n ih =>
    intro x hx hne
    have he : ∃ p : Fin 3×Site n,x p≠0 := by
      by_contra! hh
      apply hne
      funext p
      exact hh p
    obtain ⟨⟨i,j⟩,hij⟩ := he
    have he' : ∃ l : Fin 3,l≠i ∧ x (l,j)≠0 := by
      by_contra! hh
      have hs := hx.2 j
      rw [Finset.sum_eq_single i] at hs
      · exact hij hs
      · intro l _ hl
        exact hh l hl
      · simp
    obtain ⟨l,hli,hlj⟩ := he'
    have hi : 2^n≤weight n (fun k=>x (i,k)) :=
      ih _ (hx.1 i) (fun h=>hij (congrFun h j))
    have hl : 2^n≤weight n (fun k=>x (l,k)) :=
      ih _ (hx.1 l) (fun h=>hlj (congrFun h j))
    have hsum : (2^n:ℕ)+2^n≤∑ k : Fin 3,weight n (fun j=>x (k,j)) := by
      calc
        _ = ∑ k : Fin 3, ((if k=i then 2^n else 0)+(if k=l then 2^n else 0)) := by
          rw [Finset.sum_add_distrib]
          simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hk : k=i
          · subst k
            simpa [Ne.symm hli] using hi
          · by_cases hk' : k=l
            · subst k
              simpa [hli] using hl
            · simp [hk,hk']
    rw [weight_split,pow_succ]
    omega

def merge {n : ℕ} (S : Finset (Site n))
    (a : S→F) (b : {i : Site n // i∉S}→F) : Site n→F :=
  fun i=>if h : i∈S then a ⟨i,h⟩ else b ⟨i,h⟩

/-- The actual density entries of the uniform coherent code state and
its dephased mixture. Both use the same normalization and same code. -/
def coherent {n : ℕ} (p : ℂ) (x y : Site n→F) : ℂ := by
  classical
  exact if InCode n x ∧ InCode n y then p else 0

def dephased {n : ℕ} (p : ℂ) (x y : Site n→F) : ℂ := by
  classical
  exact if x=y ∧ InCode n x then p else 0

/-- For every observed set smaller than the tensor-code distance,
the actual partial-trace matrix entries agree. This gives the printed
single-copy marginal equality, including arbitrary nonconsecutive sites. -/
theorem tensor_partial_trace_equal (n : ℕ) (S : Finset (Site n))
    (hS : S.card<2^n) (p : ℂ) (a a' : S→F) :
    (∑ b : {i : Site n // i∉S}→F,coherent p (merge S a b) (merge S a' b))=
    ∑ b : {i : Site n // i∉S}→F,dephased p (merge S a b) (merge S a' b) := by
  classical
  apply Finset.sum_congr rfl
  intro b _
  let x := merge S a b
  let y := merge S a' b
  change coherent p x y=dephased p x y
  have he (hx : InCode n x) (hy : InCode n y) : x=y := by
    by_contra hne
    have hdist := tensor_distance_lower n (x-y) (code_sub n x y hx hy) (sub_ne_zero.mpr hne)
    have hweight : weight n (x-y)≤S.card := by
      unfold weight
      calc
        _ ≤ ∑ i : Site n,if i∈S then (1:ℕ) else 0 := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i∈S
          · simp [hi]
            split_ifs <;> omega
          · have hz : (x-y) i=0 := by simp [x,y,merge,hi]
            simp [hi,hz]
        _ = S.card := by simp
    omega
  by_cases hx : InCode n x
  · by_cases hy : InCode n y
    · have hxy := he hx hy
      simp [coherent,dephased,hx,hy,hxy]
    · have hne : x≠y := fun h=>hy (h ▸ hx)
      simp [coherent,dephased,hx,hy,hne]
  · simp [coherent,dephased,hx]

end
end Nightfall.GSP.TensorMarginal
