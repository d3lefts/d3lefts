import GESlowLeakRestrictionClosure

namespace Nightfall.GEv6
open Finset Classical
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Read the complete, fixed separator before constructing the continuation.
Its cardinality is a charge, not an assumption about the observer's access. -/
def readSeparator : (n : ℕ) → (Fin n → I) →
    ((Fin n → A) → ReadTree I A) → ReadTree I A
  | 0, _, next => next (fun i => Fin.elim0 i)
  | n+1, pos, next => .read (pos 0) fun a =>
      readSeparator n (fun j => pos j.succ) (fun z => next (Fin.cases a z))

theorem read_separator_fits (n : ℕ) (pos : Fin n → I)
    (next : (Fin n → A) → ReadTree I A) (q : ℕ) (h : ∀ z,Fits q (next z)) :
    Fits (n+q) (readSeparator n pos next) := by
  induction n with
  | zero => simpa only [Nat.zero_add,readSeparator] using h (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [Nat.succ_add]
    exact fun a => ih _ _ (fun z => h (Fin.cases a z))

theorem read_separator_eval (n : ℕ) (pos : Fin n → I)
    (next : (Fin n → A) → ReadTree I A) (x : I → A) :
    evalRead (fun i (y : I → A) => y i) x (readSeparator n pos next) =
      evalRead (fun i (y : I → A) => y i) x (next (fun j => x (pos j))) := by
  induction n with
  | zero =>
    change evalRead _ x (next (fun i => Fin.elim0 i)) = evalRead _ x (next _)
    congr 2
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    change evalRead _ x (readSeparator n (fun j => pos j.succ)
      (fun z => next (Fin.cases (x (pos 0)) z))) = evalRead _ x (next _)
    rw [ih]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Conditional certificates with one common residual depth can be
pasted after the actual complete separator transcript. -/
theorem separator_posterior_observation_rule (p : (I → A) → ℝ)
    (hp : ∀ x,0≤p x) (s : ℕ) (pos : Fin s → I)
    (d q : ℕ) (τ : ℝ)
    (child : ∀ z : Fin s → A, 0 < sliceMass (fun (x : I → A) j => x (pos j)) p z →
      ObservationCostAt (conditionalMass (fun (x : I → A) j => x (pos j)) p z) d τ q)
    (hτ : (∑ z,sliceMass (fun (x : I → A) j => x (pos j)) p z * τ) ≤ τ) :
    ObservationCostAt p d τ (s+q) := by
  intro f hf hd
  let pack := fun (x : I → A) j => x (pos j)
  let mass := sliceMass pack p
  let obs := fun i (x : I → A) => x i
  have hk (z : Fin s → A) : ∃ t : ReadTree I A, Fits q t ∧
      (∑ x,(if pack x=z then p x else 0)*(f x-evalRead obs x t)^2) ≤ mass z*τ := by
    by_cases hz : 0 < mass z
    · obtain ⟨t,ht,hT⟩ := child z hz f hf hd
      refine ⟨t,ht,?_⟩
      rw [treeLoss_eq_original_mse] at hT
      have hh := mul_le_mul_of_nonneg_left hT hz.le
      rw [Finset.mul_sum] at hh
      convert hh using 1
      apply sum_congr rfl
      intro x _
      unfold conditionalMass
      change _ = mass z * (((if pack x=z then p x else 0)/mass z)*_)
      field_simp [hz.ne'] <;> ring
    · have hz' : mass z=0 := le_antisymm (le_of_not_gt hz) (slice_nonneg pack p hp z)
      have hsum : (∑ x,if pack x=z then p x else 0)=0 := hz'
      have hzero (x : I → A) : (if pack x=z then p x else 0)=0 :=
        (sum_eq_zero_iff_of_nonneg fun y _ => by split <;> simp [hp]).mp hsum x (mem_univ x)
      exact ⟨.stop 0,by cases q <;> trivial,by simp [hzero,hz']⟩
  choose t hfit hcost using hk
  refine ⟨readSeparator s pos t,read_separator_fits s pos t q hfit,?_⟩
  rw [treeLoss_eq_original_mse]
  simp_rw [read_separator_eval]
  change (∑ x,p x*(f x-evalRead obs x (t (pack x)))^2)≤τ
  calc
    _ = ∑ z,∑ x,(if pack x=z then p x else 0)*(f x-evalRead obs x (t z))^2 := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (pack x)]
      · simp
      · intro z _ hz
        simp [Ne.symm hz]
      · simp
    _ ≤ ∑ z,mass z*τ := sum_le_sum fun z _ => hcost z
    _ ≤ _ := hτ

end
end Nightfall.GEv6
