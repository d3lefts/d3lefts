import GETensorPairReadouts
import GETensorAxisShadow

/-! A uniform binary secret induces exactly uniform one- and two-site
marginals. Fiber sizes are proved by translations, not enumeration. -/
namespace Nightfall.GEv6
open Finset

noncomputable def uniformFiniteLaw (A : Type) [Fintype A] : A → ℝ :=
  fun _ => 1 / (Fintype.card A : ℝ)

theorem uniform_finite_law_total (A : Type) [Fintype A] [Nonempty A] :
    ∑ x, uniformFiniteLaw A x = 1 := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  unfold uniformFiniteLaw
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem uniform_finite_law_push_surjective {A B : Type}
    [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [DecidableEq B]
    (f : A →+ B) (hf : Function.Surjective f) :
    finiteEntropyPush f (uniformFiniteLaw A) = uniformFiniteLaw B := by
  classical
  have hc (y z : B) : finiteEntropyPush f (uniformFiniteLaw A) y =
      finiteEntropyPush f (uniformFiniteLaw A) z := by
    obtain ⟨d,hd⟩ := hf (z-y)
    let e : A ≃ A :=
      { toFun := fun x => x+d
        invFun := fun x => x-d
        left_inv := by intro x; simp
        right_inv := by intro x; simp }
    have htranslate (x : A) : f (e x) = z ↔ f x = y := by
      change f (x+d) = z ↔ _
      rw [map_add, hd]
      constructor
      · intro h
        calc
          f x = (f x+(z-y))-(z-y) := by abel
          _ = z-(z-y) := congrArg (fun u : B => u-(z-y)) h
          _ = y := by abel
      · intro h
        rw [h]
        abel
    unfold finiteEntropyPush
    calc
      (∑ x, if f x = y then uniformFiniteLaw A x else 0) =
          ∑ x, (if f (e x) = z then uniformFiniteLaw A (e x) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : f x = y
        · simp [(htranslate x).mpr h, h, uniformFiniteLaw]
        · simp [show f (e x) ≠ z from fun e' => h ((htranslate x).mp e'), h]
      _ = _ := Equiv.sum_comp e (fun x => if f x = z then uniformFiniteLaw A x else 0)
  funext y
  have ht : (∑ z, finiteEntropyPush f (uniformFiniteLaw A) z) = 1 :=
    (finite_entropy_push_total f (uniformFiniteLaw A)).trans (uniform_finite_law_total A)
  have hm : (Fintype.card B : ℝ) * finiteEntropyPush f (uniformFiniteLaw A) y = 1 := by
    calc
      _ = ∑ _z : B, finiteEntropyPush f (uniformFiniteLaw A) y := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
        rw [← ht]
        exact Finset.sum_congr rfl (fun z _ => hc y z)
  have hpos : 0 < (Fintype.card B : ℝ) := by positivity
  exact (eq_div_iff hpos.ne').2 (by simpa [mul_comm] using hm)

namespace TensorAxis

theorem evaluation_add (L : ℕ) (f g : BasisSites L → ZMod 2) (z : Sites L) :
    evaluate L (f+g) z = evaluate L f z + evaluate L g z := by
  induction L with
  | zero => rfl
  | succ L ih =>
    change Fin 3 × Sites L at z
    obtain ⟨i,x⟩ := z
    have e (a b c d : ZMod 2) (j : Fin 3) :
        branch (a+c) (b+d) j = branch a b j + branch c d j := by
      by_cases h : j = 0
      · simp [branch,h]
      · by_cases h' : j = 1
        · simp [branch,h,h']
        · simp [branch,h,h']
          ring
    let f0 : BasisSites L → ZMod 2 := fun y => f (0,y)
    let f1 : BasisSites L → ZMod 2 := fun y => f (1,y)
    let g0 : BasisSites L → ZMod 2 := fun y => g (0,y)
    let g1 : BasisSites L → ZMod 2 := fun y => g (1,y)
    change branch (evaluate L (f0+g0) x) (evaluate L (f1+g1) x) i =
      branch (evaluate L f0 x) (evaluate L f1 x) i +
        branch (evaluate L g0 x) (evaluate L g1 x) i
    rw [ih, ih]
    exact e _ _ _ _ _

theorem evaluation_zero (L : ℕ) (z : Sites L) :
    evaluate L (0 : BasisSites L → ZMod 2) z = 0 := by
  have h := evaluation_add L (0 : BasisSites L → ZMod 2) 0 z
  rw [zero_add] at h
  exact add_left_cancel (by simpa only [add_zero] using h.symm :
    evaluate L (0 : BasisSites L → ZMod 2) z + evaluate L 0 z =
      evaluate L 0 z + 0)

theorem uniform_single_readout (L : ℕ) (z : Sites L) :
    finiteEntropyPush (fun q : BasisSites L → ZMod 2 => evaluate L q z)
      (uniformFiniteLaw (BasisSites L → ZMod 2)) = uniformFiniteLaw (ZMod 2) := by
  let f : (BasisSites L → ZMod 2) →+ ZMod 2 :=
    { toFun := fun q => evaluate L q z
      map_zero' := evaluation_zero L z
      map_add' := fun a b => evaluation_add L a b z }
  exact uniform_finite_law_push_surjective f (single_site_readout_surjective L z)

theorem uniform_pair_readout (L : ℕ) (z w : Sites L) (hzw : z ≠ w) :
    finiteEntropyPush (fun q : BasisSites L → ZMod 2 => (evaluate L q z, evaluate L q w))
      (uniformFiniteLaw (BasisSites L → ZMod 2)) = uniformFiniteLaw (ZMod 2 × ZMod 2) := by
  let f : (BasisSites L → ZMod 2) →+ (ZMod 2 × ZMod 2) :=
    { toFun := fun q => (evaluate L q z, evaluate L q w)
      map_zero' := Prod.ext (evaluation_zero L z) (evaluation_zero L w)
      map_add' := fun a b => Prod.ext (evaluation_add L a b z) (evaluation_add L a b w) }
  exact uniform_finite_law_push_surjective f (pair_site_readout_surjective L z w hzw)

end TensorAxis
end Nightfall.GEv6
