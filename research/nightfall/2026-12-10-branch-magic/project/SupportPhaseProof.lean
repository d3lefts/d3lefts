import SupportPhaseStatements
import CoreProof

namespace BranchMagic

private theorem mod8_criterion {J V : Type} [AddMonoid V]
    (Y : Finset J) (y : J → V →+ ZMod 2) (o e u : J → ℤ) :
    (∀ x : V, (∑ j ∈ Y, (o j + 2*e j + 4*u j) *
      (4*bitInt (y j x)-2)) % 8 = 4) ↔
      (∑ j ∈ Y, o j) % 2 = 0 ∧
      (∀ x : V, (∑ j ∈ Y, o j * bitInt (y j x)) % 2 = 0) ∧
      ((∑ j ∈ Y, o j) / 2 + ∑ j ∈ Y, e j) % 2 = 1 := by
  let O : ℤ := ∑ j ∈ Y, o j
  let E : ℤ := ∑ j ∈ Y, e j
  let T : V → ℤ := fun x => ∑ j ∈ Y, o j * bitInt (y j x)
  have hform (x : V) :
      (∑ j ∈ Y, (o j + 2*e j + 4*u j) * (4*bitInt (y j x)-2)) =
        4*T x - 2*O - 4*E +
          8*(∑ j ∈ Y, (e j*bitInt (y j x) + 2*u j*bitInt (y j x) - u j)) := by
    dsimp [O, E, T]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmod (x : V) :
      ((∑ j ∈ Y, (o j + 2*e j + 4*u j) * (4*bitInt (y j x)-2)) % 8 = 4) ↔
        (4*T x - 2*O - 4*E) % 8 = 4 := by
    rw [hform x]
    omega
  have hzero : T 0 = 0 := by simp [T, bitInt]
  change (∀ x, _) ↔ O % 2 = 0 ∧ (∀ x, T x % 2 = 0) ∧
    (O/2+E) % 2 = 1
  constructor
  · intro h
    have hz := (hmod 0).mp (h 0)
    rw [hzero] at hz
    have ho : O % 2 = 0 := by omega
    have he : (O/2+E)%2 = 1 := by omega
    refine ⟨ho, ?_, he⟩
    intro x
    have hh := (hmod x).mp (h x)
    omega
  · rintro ⟨ho, ht, he⟩ x
    apply (hmod x).mpr
    have hh := ht x
    omega

private theorem binary_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem third_level_pair_criterion : thirdLevelPairCriterion := by
  classical
  intro J V instJ instV y o e u g v
  dsimp only
  have hdiff (x : V) :
      phaseExponent y o e u x - phaseExponent y o e u (x+g) -
        phaseExponent y o e u (x+v) + phaseExponent y o e u (x+g+v) =
      ∑ j ∈ (Finset.univ.filter (fun j : J => y j g = 1 ∧ y j v = 1)),
        (o j + 2*e j + 4*u j) * (4*bitInt (y j x)-2) := by
    simp only [phaseExponent, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    have hp := parity_difference V (y j) x g v
    calc
      _ = (o j+2*e j+4*u j) *
        (bitInt (y j x)-bitInt (y j (x+g))-bitInt (y j (x+v))+
          bitInt (y j (x+g+v))) := by ring
      _ = (o j+2*e j+4*u j) *
          (bitInt (y j g) * bitInt (y j v) * (4*bitInt (y j x)-2)) := by rw [hp]
      _ = _ := by
        rcases binary_cases (y j g) with hg|hg <;>
          rcases binary_cases (y j v) with hv|hv <;>
          simp [hg,hv,bitInt]
  simp_rw [hdiff]
  exact mod8_criterion _ y o e u

theorem css_support_lower : cssSupportLower := by
  classical
  intro I F instI instD instF instM p l D E i wt d k hl hdl htri hmin
    hactive hpar hinc hspan
  let B : Submodule (ZMod 2) F :=
    Submodule.span (ZMod 2) {b : F | p b = 0 ∧ wt b ≤ k}
  let N : (I → F) →ₗ[ZMod 2] F :=
    { toFun := fun a => a i - p (a i) • l
      map_add' := by
        intro a b
        simp only [Pi.add_apply, map_add, add_smul]
        abel
      map_smul' := by
        intro c a
        simp [Pi.smul_apply, map_smul, smul_sub, smul_smul, smul_eq_mul] }
  have hsub :
      Submodule.span (ZMod 2) {a : I → F | a ∈ E ∧ (∑ j, wt (a j)) ≤ k}
        ≤ B.comap N := by
    apply Submodule.span_le.mpr
    intro a ha
    have haE : a ∈ E := ha.1
    have haw : (∑ j, wt (a j)) ≤ k := ha.2
    change N a ∈ B
    apply Submodule.subset_span
    change p (N a) = 0 ∧ wt (N a) ≤ k
    constructor
    · change p (a i - p (a i) • l) = 0
      simp [map_sub, map_smul, smul_eq_mul, hl]
    · by_cases h0 : p (a i) = 0
      · have hsingle : wt (a i) ≤ ∑ j, wt (a j) :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (wt (a j))) (Finset.mem_univ i)
        change wt (a i - p (a i) • l) ≤ k
        simpa [h0] using hsingle.trans haw
      · obtain ⟨j, hji, hj⟩ := hactive (fun j => p (a j)) (hpar a haE) h0
        have hjw := hmin (a j) hj
        have hp : wt (a i) + wt (a j) ≤ ∑ t, wt (a t) := by
          calc
            _ = ∑ t ∈ ({i,j} : Finset I), wt (a t) := by simp [Ne.symm hji]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        have h1 : p (a i) = 1 := (binary_cases _).resolve_left h0
        calc
          wt (N a) = wt (a i - l) := by
            change wt (a i - p (a i) • l) = wt (a i - l)
            rw [h1, one_smul]
          _ ≤ wt (a i) + wt l := htri _ _
          _ ≤ k := by omega
  change B = LinearMap.ker p
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro b hb
    exact hb.1
  · intro b hb
    have hb0 : p b = 0 := hb
    have ha : Pi.single i b ∈
        Submodule.span (ZMod 2) {a : I → F | a ∈ E ∧ (∑ j, wt (a j)) ≤ k} := by
      rw [hspan]
      exact hinc b hb0
    have hm := hsub ha
    change N (Pi.single i b) ∈ B at hm
    have hn : N (Pi.single i b) = b := by
      change ((Pi.single i b : I → F) i) - p ((Pi.single i b : I → F) i) • l = b
      simp [hb0]
    rwa [hn] at hm

end BranchMagic
