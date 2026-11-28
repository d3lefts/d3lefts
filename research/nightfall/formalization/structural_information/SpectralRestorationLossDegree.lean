import Mathlib

/-! Concrete original-coordinate decision trees and bounded loss transfer.
LocalDegree is the additive closure of functions of at most k coordinates,
i.e. the local-sum degree notion used in polynomial-law paths. -/
set_option maxHeartbeats 4000000
namespace Nightfall.WeightedRestoration
open Finset
variable {ι : Type*} [DecidableEq ι]

inductive LocalDegree (k : ℕ) : ((ι → Bool) → ℝ) → Prop
  | atom (S : Finset ι) (hS : S.card ≤ k) (f : (ι → Bool) → ℝ)
      (h : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : LocalDegree k f
  | add {f g : (ι → Bool) → ℝ} (hf : LocalDegree k f) (hg : LocalDegree k g) :
      LocalDegree k (fun x => f x + g x)

theorem local_mono {k l : ℕ} (hkl : k ≤ l) {f : (ι → Bool) → ℝ}
    (hf : LocalDegree k f) : LocalDegree l f := by
  induction hf with
  | atom S hS f h => exact LocalDegree.atom S (hS.trans hkl) f h
  | add hf hg ihf ihg => exact LocalDegree.add ihf ihg

theorem local_const (a : ℝ) : LocalDegree (ι := ι) 0 (fun _ => a) :=
  LocalDegree.atom ∅ (by simp) _ (by intros; rfl)

theorem local_mul_atom {k l : ℕ} (S : Finset ι) (hS : S.card ≤ k)
    (f : (ι → Bool) → ℝ) (hdep : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    {g : (ι → Bool) → ℝ} (hg : LocalDegree l g) :
    LocalDegree (k+l) (fun x => f x * g x) := by
  induction hg with
  | atom T hT g hdep' =>
      apply LocalDegree.atom (S ∪ T) ((Finset.card_union_le _ _).trans (Nat.add_le_add hS hT))
      intro x y hxy
      rw [hdep x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
          hdep' x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]
  | @add g h hg hh ihg ihh =>
      convert LocalDegree.add ihg ihh using 1
      funext x
      ring

theorem local_mul {k l : ℕ} {f g : (ι → Bool) → ℝ}
    (hf : LocalDegree k f) (hg : LocalDegree l g) :
    LocalDegree (k+l) (fun x => f x * g x) := by
  induction hf with
  | atom S hS f hdep => exact local_mul_atom S hS f hdep hg
  | @add f h hf hh ihf ihh =>
      convert LocalDegree.add ihf ihh using 1
      funext x
      ring

theorem local_scale {k : ℕ} {f : (ι → Bool) → ℝ} (hf : LocalDegree k f) (a : ℝ) :
    LocalDegree k (fun x => a*f x) := by
  simpa using (local_mul (local_const (ι := ι) a) hf)

inductive BitTree (ι : Type*) where
  | leaf (value : ℝ)
  | query (i : ι) (zero one : BitTree ι)

namespace BitTree

def depth : BitTree ι → ℕ
  | .leaf _ => 0
  | .query _ l r => 1+max (depth l) (depth r)

def eval : BitTree ι → (ι → Bool) → ℝ
  | .leaf v, _ => v
  | .query i l r, x => if x i = true then eval r x else eval l x

def mapLeaves (F : ℝ → ℝ) : BitTree ι → BitTree ι
  | .leaf v => .leaf (F v)
  | .query i l r => .query i (mapLeaves F l) (mapLeaves F r)

@[simp] theorem depth_map (F : ℝ → ℝ) (t : BitTree ι) :
    depth (mapLeaves F t) = depth t := by
  induction t <;> simp [mapLeaves, depth, *]

@[simp] theorem eval_map (F : ℝ → ℝ) (t : BitTree ι) (x : ι → Bool) :
    eval (mapLeaves F t) x = F (eval t x) := by
  induction t with
  | leaf v => rfl
  | query i l r ihl ihr =>
      by_cases h : x i = true <;> simp [mapLeaves,eval,h,ihl,ihr]

def bitIndicator (i : ι) (b : Bool) (x : ι → Bool) : ℝ :=
  if x i = b then 1 else 0

theorem local_indicator (i : ι) (b : Bool) : LocalDegree 1 (bitIndicator i b) := by
  apply LocalDegree.atom {i} (by simp)
  intro x y h
  have he := h i (by simp)
  simp [bitIndicator,he]

theorem local_eval (t : BitTree ι) : LocalDegree (depth t) (eval t) := by
  induction t with
  | leaf v => exact local_const v
  | query i l r ihl ihr =>
      have hl : 1+depth l ≤ depth (.query i l r) :=
        Nat.add_le_add_left (Nat.le_max_left _ _) _
      have hr : 1+depth r ≤ depth (.query i l r) :=
        Nat.add_le_add_left (Nat.le_max_right _ _) _
      have hL := local_mono hl (local_mul (local_indicator i false) ihl)
      have hR := local_mono hr (local_mul (local_indicator i true) ihr)
      have he : (fun x => bitIndicator i false x * eval l x +
          bitIndicator i true x * eval r x) = eval (.query i l r) := by
        funext x
        cases h : x i <;> simp [bitIndicator,eval,h]
      rw [← he]
      exact LocalDegree.add hL hR

/-- Squaring leaf outputs does not increase query depth. -/
theorem local_eval_sq (t : BitTree ι) :
    LocalDegree (depth t) (fun x => (eval t x)^2) := by
  have h := local_eval (mapLeaves (fun v => v^2) t)
  rw [depth_map] at h
  have he : eval (mapLeaves (fun v => v^2) t) = fun x => (eval t x)^2 := by
    funext x
    exact eval_map _ _ _
  rwa [he] at h

end BitTree

theorem local_squared_loss {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : LocalDegree d f) (t : BitTree ι) :
    LocalDegree (max (2*d) (d+ t.depth)) (fun x => (f x-t.eval x)^2) := by
  let k := max (2*d) (d+t.depth)
  have h1 : d+d ≤ k := by dsimp [k]; omega
  have h2 : d+t.depth ≤ k := Nat.le_max_right _ _
  have h3 : t.depth ≤ k := by omega
  have hff := local_mono h1 (local_mul hf hf)
  have hft := local_mono h2 (local_scale (local_mul hf (BitTree.local_eval t)) (-2))
  have htt := local_mono h3 (BitTree.local_eval_sq t)
  change LocalDegree k _
  convert LocalDegree.add (LocalDegree.add hff hft) htt using 1
  funext x
  ring

/-- Actual transfer of squared risk for a deterministic bit tree from a
bounded local-degree discrepancy assumption. No loss-degree premise. -/
theorem tree_loss_transfer {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : LocalDegree d f) (t : BitTree ι)
    (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (htb : ∀ x, 0 ≤ t.eval x ∧ t.eval x ≤ 1)
    (s : Finset (ι → Bool)) (p q : (ι → Bool) → ℝ) (tau eta : ℝ)
    (hproxy : ∑ x ∈ s, q x*(f x-t.eval x)^2 ≤ tau)
    (hdisc : ∀ g : (ι → Bool) → ℝ, LocalDegree (max (2*d) (d+t.depth)) g →
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      |(∑ x ∈ s, p x*g x)-(∑ x ∈ s, q x*g x)| ≤ eta) :
    ∑ x ∈ s, p x*(f x-t.eval x)^2 ≤ tau+eta := by
  have hb (x : ι → Bool) : 0 ≤ (f x-t.eval x)^2 ∧ (f x-t.eval x)^2 ≤ 1 := by
    have h1 := hfb x
    have h2 := htb x
    have hl : -1 ≤ f x-t.eval x := by linarith [h1.1,h2.2]
    have hu : f x-t.eval x ≤ 1 := by linarith [h1.2,h2.1]
    exact ⟨sq_nonneg _, by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 1+(f x-t.eval x))]⟩
  have h := hdisc _ (local_squared_loss hf t) hb
  have hd := (le_abs_self _).trans h
  linarith

#print axioms local_mul
#print axioms BitTree.local_eval
#print axioms BitTree.local_eval_sq
#print axioms local_squared_loss
#print axioms tree_loss_transfer
end Nightfall.WeightedRestoration
