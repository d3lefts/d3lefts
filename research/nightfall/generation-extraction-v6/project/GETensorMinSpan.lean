import GETensorMinWords
import Mathlib

/-! Corollary 9.1: minimum-word cardinality and spanning in the actual
axis-parity code. Each pure word is indexed by its unique zero slice
on each axis; recursively lifting through two different zero slices
generates every codeword. -/
namespace Nightfall.GEv6.TensorAxis
open Finset
open Classical
noncomputable section

def sitesFintype : (L : ℕ) → Fintype (Sites L)
  | 0 => by
    change Fintype PUnit
    infer_instance
  | L+1 => by
    change Fintype (Fin 3 × Sites L)
    letI := sitesFintype L
    infer_instance

instance (L : ℕ) : Fintype (Sites L) := sitesFintype L

def basisSitesFintype : (L : ℕ) → Fintype (BasisSites L)
  | 0 => by
    change Fintype PUnit
    infer_instance
  | L+1 => by
    change Fintype (Fin 2 × BasisSites L)
    letI := basisSitesFintype L
    infer_instance

instance (L : ℕ) : Fintype (BasisSites L) := basisSitesFintype L

theorem sites_card (L : ℕ) : Nat.card (Sites L) = 3^L := by
  induction L with
  | zero => change Nat.card PUnit = _; simp
  | succ L ih =>
    change Nat.card (Fin 3 × Sites L) = _
    rw [Nat.card_prod,ih,pow_succ]
    simp [mul_comm]

theorem basisSites_card (L : ℕ) : Nat.card (BasisSites L) = 2^L := by
  induction L with
  | zero => change Nat.card PUnit = _; simp
  | succ L ih =>
    change Nat.card (Fin 2 × BasisSites L) = _
    rw [Nat.card_prod,ih,pow_succ]
    simp [mul_comm]

theorem pureWord_injective (L : ℕ) : Function.Injective (pureWord L) := by
  induction L with
  | zero =>
    intro r s h
    change PUnit at r s
    exact Subsingleton.elim r s
  | succ L ih =>
    intro r s h
    obtain ⟨i,r⟩ := r
    obtain ⟨j,s⟩ := s
    have hij : i=j := by
      by_contra hn
      apply pureWord_nonzero L s
      funext x
      have he := congrFun h (i,x)
      change (if i=i then 0 else pureWord L r x) =
        (if i=j then 0 else pureWord L s x) at he
      rw [if_pos rfl,if_neg hn] at he
      exact he.symm
    subst j
    have hex : ∃ j : Fin 3, j ≠ i := by
      by_cases hi : i=0
      · exact ⟨1,by rw [hi]; decide⟩
      · exact ⟨0,Ne.symm hi⟩
    obtain ⟨j,hj⟩ := hex
    have hrs : pureWord L r = pureWord L s := by
      funext x
      have he := congrFun h (j,x)
      change (if j=i then 0 else pureWord L r x) =
        (if j=i then 0 else pureWord L s x) at he
      rwa [if_neg hj,if_neg hj] at he
    have hr := ih hrs
    subst s
    rfl

def axisCode (L : ℕ) : Submodule (ZMod 2) (Sites L → ZMod 2) where
  carrier := {w | AxisParity L w}
  zero_mem' := axisParity_zero L
  add_mem' := fun ha hb => axis_parity_add L _ _ ha hb
  smul_mem' := by
    intro a w hw
    have h : a=0 ∨ a=1 := by revert a; decide
    rcases h with rfl | rfl
    · rw [zero_smul]
      exact axisParity_zero L
    · rwa [one_smul]

def liftPure (L : ℕ) (j : Fin 3) :
    (Sites L → ZMod 2) →ₗ[ZMod 2] (Sites (L+1) → ZMod 2) where
  toFun v z := if z.1=j then 0 else v z.2
  map_add' a b := by
    funext z
    obtain ⟨i,x⟩ := z
    change (if i=j then 0 else a x+b x) =
      (if i=j then 0 else a x)+(if i=j then 0 else b x)
    by_cases h : i=j <;> simp [h]
  map_smul' a b := by
    funext z
    obtain ⟨i,x⟩ := z
    change (if i=j then 0 else a*b x) =
      a*(if i=j then 0 else b x)
    by_cases h : i=j <;> simp [h]

theorem liftPure_mem_span (L : ℕ) (j : Fin 3) (v : Sites L → ZMod 2)
    (hv : v ∈ Submodule.span (ZMod 2) (Set.range (pureWord L))) :
    liftPure L j v ∈ Submodule.span (ZMod 2) (Set.range (pureWord (L+1))) := by
  have hmap : Submodule.map (liftPure L j) (Submodule.span (ZMod 2) (Set.range (pureWord L))) ≤
      Submodule.span (ZMod 2) (Set.range (pureWord (L+1))) := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,⟨r,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨(j,r),rfl⟩
  exact hmap ⟨v,hv,rfl⟩

/-- The minimum-weight nonzero words span the actual tensor code at
every depth. The proof is constructive by two recursive lifts. -/
theorem axisCode_span_pure (L : ℕ) :
    Submodule.span (ZMod 2) (Set.range (pureWord L)) = axisCode L := by
  induction L with
  | zero =>
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact pureWord_parity 0 r
    · intro w hw
      by_cases hz : w=0
      · rw [hz]
        exact Submodule.zero_mem _
      · apply Submodule.subset_span
        refine ⟨PUnit.unit,?_⟩
        funext x
        cases x
        have hn : w PUnit.unit ≠ 0 := by
          intro h
          apply hz
          funext y
          cases y
          exact h
        have hh : ∀ a : ZMod 2, a ≠ 0 → a=1 := by decide
        exact (hh _ hn).symm
  | succ L ih =>
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact pureWord_parity (L+1) r
    · intro w hw
      have hp : AxisParity (L+1) w := hw
      let a : Sites L → ZMod 2 := fun x => w (0,x)
      let b : Sites L → ZMod 2 := fun x => w (1,x)
      have ha : a ∈ axisCode L := hp.2 0
      have hb : b ∈ axisCode L := hp.2 1
      rw [← ih] at ha hb
      have h1 := liftPure_mem_span L 1 a ha
      have h2 := liftPure_mem_span L 0 b hb
      have he : w = liftPure L 1 a + liftPure L 0 b := by
        funext z
        obtain ⟨i,x⟩ := z
        change w (i,x) = (if i=1 then 0 else w (0,x)) +
          (if i=0 then 0 else w (1,x))
        fin_cases i
        · simp
        · simp
        · have h : ∀ a b c : ZMod 2, a+b+c=0 → c=a+b := by decide
          simpa using h _ _ _ (hp.1 x)
      rw [he]
      exact Submodule.add_mem _ h1 h2

def pureToMinimum (L : ℕ) : Sites L ≃
    {w : Sites L → ZMod 2 // AxisParity L w ∧ w ≠ 0 ∧ axisWeight L w = 2^L} :=
  Equiv.ofBijective
    (fun r => ⟨pureWord L r,pureWord_parity L r,pureWord_nonzero L r,pureWord_weight L r⟩)
    ⟨fun a b h => pureWord_injective L (congrArg Subtype.val h),by
      intro w
      obtain ⟨r,hr⟩ := minimum_word_pure L w.val w.property.1 w.property.2.1 w.property.2.2
      exact ⟨r,Subtype.ext hr.symm⟩⟩

theorem minimum_word_count (L : ℕ) :
    Nat.card {w : Sites L → ZMod 2 // AxisParity L w ∧ w ≠ 0 ∧ axisWeight L w = 2^L} = 3^L :=
  (Nat.card_congr (pureToMinimum L).symm).trans (sites_card L)

end
end Nightfall.GEv6.TensorAxis
