import GSReached
import GSClassicalStatements

/-! Linear duality for binary codes: double dual, patterns on a set of sites, dimensions. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dot_comm (u x : Word ι) : ∑ i, u i * x i = ∑ i, x i * u i :=
  Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The words that vanish on `A`. -/
def vanish (A : Finset ι) : Code ι where
  carrier := {w | ∀ i ∈ A, w i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb i hi => by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  smul_mem' := fun t a ha i hi => by rw [Pi.smul_apply, ha i hi, smul_zero]

/-- The words supported in `A`. -/
def inside (A : Finset ι) : Code ι where
  carrier := {w | ∀ i, i ∉ A → w i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb i hi => by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  smul_mem' := fun t a ha i hi => by rw [Pi.smul_apply, ha i hi, smul_zero]

theorem mem_code_of_dual {C : Code ι} {x : Word ι}
    (h : ∀ u ∈ dualCode C, ∑ i, u i * x i = 0) : x ∈ C := by
  by_contra hx
  obtain ⟨u, hu, hne⟩ := exists_dual_sep C hx
  exact hne (h u hu)

/-- If `u` kills every codeword that vanishes on `A`, its coset has a word inside `A`. -/
theorem exists_inside {C : Code ι} {A : Finset ι} {u : Word ι}
    (h : ∀ c ∈ C, (∀ i ∈ A, c i = 0) → ∑ i, u i * c i = 0) :
    ∃ v ∈ dualCode C, ∀ i, i ∉ A → (u + v) i = 0 := by
  have hmem : u ∈ dualCode C ⊔ inside A := by
    by_contra hnot
    obtain ⟨w, hw, hne⟩ := exists_sep (dualCode C ⊔ inside A) hnot
    apply hne
    rw [dot_comm]
    refine h w (mem_code_of_dual fun v hv => ?_) fun i hi => ?_
    · rw [dot_comm]
      exact hw v (Submodule.mem_sup_left hv)
    · have hu : unitWord i ∈ inside A := fun j hj => unitWord_ne fun e => hj (e ▸ hi)
      have h1 := hw _ (Submodule.mem_sup_right hu)
      rw [dot_comm, sum_unitWord] at h1
      exact h1
  obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp hmem
  have hw' : ∀ i, i ∉ A → w i = 0 := hw
  refine ⟨v, hv, fun i hi => ?_⟩
  rw [← hvw, Pi.add_apply, Pi.add_apply, hw' i hi, add_zero, z2_add_self]

/-- Below `h_D` there is a word off the code that every small set of sites confuses with a
codeword. -/
theorem exists_hidden {C : Code ι} {k : ℕ} (hk : k < dualOrder C) :
    ∃ x₀, x₀ ∉ C ∧ ∀ A : Finset ι, A.card ≤ k → ∃ c ∈ C, ∀ i ∈ A, x₀ i = c i := by
  let E : Code ι := Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ k}
  have hEle : E ≤ dualCode C := Submodule.span_le.mpr fun v hv => hv.1
  have hEne : ¬ dualCode C ≤ E := fun h => absurd (Nat.sInf_le (s := {w | Submodule.span
    (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ w} = dualCode C}) (le_antisymm hEle h))
    (not_le.mpr hk)
  obtain ⟨u₀, hu₀, hu₀E⟩ : ∃ u ∈ dualCode C, u ∉ E := by
    by_contra hall
    push Not at hall
    exact hEne hall
  obtain ⟨x₀, hx₀, hne⟩ := exists_dual_sep E hu₀E
  refine ⟨x₀, fun h => hne ?_, fun A hA => ?_⟩
  · rw [dot_comm]
    exact hu₀ x₀ h
  have hmem : x₀ ∈ C ⊔ vanish A := by
    by_contra hnot
    obtain ⟨u, hu, hux⟩ := exists_sep (C ⊔ vanish A) hnot
    have huC : u ∈ dualCode C := fun c hc => hu c (Submodule.mem_sup_left hc)
    have huA : ∀ i, i ∉ A → u i = 0 := by
      intro i hi
      have hw : unitWord i ∈ vanish A := fun j hj => unitWord_ne fun e => hi (e ▸ hj)
      have h := hu _ (Submodule.mem_sup_right hw)
      rw [dot_comm, sum_unitWord] at h
      exact h
    apply hux
    rw [dot_comm]
    exact hx₀ u (Submodule.subset_span ⟨huC, (wt_le_card A huA).trans hA⟩)
  obtain ⟨c, hc, w, hw, hcw⟩ := Submodule.mem_sup.mp hmem
  have hw' : ∀ i ∈ A, w i = 0 := hw
  exact ⟨c, hc, fun i hi => by rw [← hcw, Pi.add_apply, hw' i hi, add_zero]⟩

theorem covRadius_spec (D : Code ι) (x : Word ι) : ∃ v ∈ D, wt (x + v) ≤ covRadius D := by
  have h : covRadius D ∈ {t | ∀ x : Word ι, ∃ v ∈ D, wt (x + v) ≤ t} :=
    Nat.sInf_mem ⟨Fintype.card ι, fun x => ⟨0, D.zero_mem, Finset.card_le_univ _⟩⟩
  exact h x

theorem exists_deep {D : Code ι} {k : ℕ} (hk : k < covRadius D) :
    ∃ x : Word ι, ∀ v ∈ D, k < wt (x + v) := by
  by_contra hall
  push Not at hall
  exact absurd (Nat.sInf_le (s := {t | ∀ x : Word ι, ∃ v ∈ D, wt (x + v) ≤ t}) hall)
    (not_le.mpr hk)

/-- A word that meets every codeword bounds the covering radius of the dual. -/
theorem covRadius_le_wt {C : Code ι} {g : Word ι} (hg : Meets C g) :
    covRadius (dualCode C) ≤ wt g := by
  refine Nat.sInf_le fun x => ?_
  obtain ⟨v, hv, h⟩ := exists_inside (C := C) (A := diffSites g 0) (u := x) (by
    intro c hc h0
    have hc0 : c = 0 := by
      by_contra hne
      obtain ⟨i, hi, hi'⟩ := hg c hc hne
      exact hi' (h0 i ((mem_supp g i).mpr hi))
    rw [hc0]
    simp)
  exact ⟨v, hv, wt_le_card _ h⟩

/-- `dim C + dim C^⊥ = n`. -/
theorem finrank_dual (C : Code ι) :
    Module.finrank (ZMod 2) (dualCode C) + Module.finrank (ZMod 2) C = Fintype.card ι := by
  let Φ : Word ι →ₗ[ZMod 2] (C →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun v =>
        { toFun := fun c => ∑ i, v i * (c : Word ι) i
          map_add' := fun a b => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun t a => by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun a b => by
        ext c
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, LinearMap.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun t a => by
        ext c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker Φ = dualCode C := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro h c hc
      exact LinearMap.congr_fun h ⟨c, hc⟩
    · intro h
      ext c
      exact h c c.2
  have hrange : LinearMap.range Φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro f
    obtain ⟨F, hF⟩ := LinearMap.exists_extend f
    refine ⟨fun i => F (fun j => if i = j then 1 else 0), ?_⟩
    ext c
    have h1 : F (c : Word ι) = f c := LinearMap.congr_fun hF c
    rw [← h1, LinearMap.pi_apply_eq_sum_univ F (c : Word ι)]
    show ∑ i, F (fun j => if i = j then 1 else 0) * (c : Word ι) i = _
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker, hrange, finrank_top, Module.finrank_fintype_fun_eq_card] at h
  have h2 : Module.finrank (ZMod 2) (C →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) C :=
    Subspace.dual_finrank_eq
  omega

/-- A basis of a code inside any spanning set. -/
theorem exists_basis_in (D : Code ι) (S : Set (Word ι))
    (hS : Submodule.span (ZMod 2) S = D) :
    ∃ v : Fin (Module.finrank (ZMod 2) D) → Word ι, (∀ j, v j ∈ S) ∧
      LinearIndependent (ZMod 2) v ∧ Submodule.span (ZMod 2) (Set.range v) = D := by
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent (ZMod 2) S
  haveI : Finite b := Set.Finite.to_subtype (Set.toFinite b)
  letI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank (ZMod 2) D := by
    rw [← hS, ← hspan]
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe] at h
    exact h.symm
  let e : Fin (Module.finrank (ZMod 2) D) ≃ b :=
    (finCongr hcard.symm).trans (Fintype.equivFin b).symm
  refine ⟨fun j => (e j : Word ι), fun j => hbS (e j).2, hli.comp e e.injective, ?_⟩
  have hr : Set.range (fun j => (e j : Word ι)) = b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  rw [hr, hspan, hS]

end Nightfall.GeometryOfStatistics
