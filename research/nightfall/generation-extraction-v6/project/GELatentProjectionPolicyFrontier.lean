import GELatentProjectionBlockAverage

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section
variable {S A : Type} [Fintype A]

/-- A stopped branch contributes once at every later level, whereas a
paid read expands into all its answer states. Bayes states carry their
unnormalized mass, so frontier sums do not duplicate probability. -/
def frontierSum (next : S → Option (A → S)) (f : S → ℝ) : ℕ → S → ℝ
  | 0, s => f s
  | n+1, s => match next s with
    | none => f s
    | some kids => ∑ b, frontierSum next f n (kids b)

def localDrop (next : S → Option (A → S)) (f : S → ℝ) (s : S) : ℝ :=
  match next s with
  | none => 0
  | some kids => f s - ∑ b, f (kids b)

theorem frontierSum_mono
    (next : S → Option (A → S)) (f g : S → ℝ) (h : ∀ s,f s≤g s)
    (n : ℕ) (s : S) : frontierSum next f n s ≤ frontierSum next g n s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih =>
    cases hs : next s with
    | none => simpa [frontierSum,hs] using h s
    | some kids =>
      simp only [frontierSum,hs]
      exact Finset.sum_le_sum fun b _ => ih (kids b)

theorem local_drop_frontier_telescope
    (next : S → Option (A → S)) (f : S → ℝ)
    (n : ℕ) (s : S) :
    frontierSum next (localDrop next f) n s =
      frontierSum next f n s - frontierSum next f (n+1) s := by
  induction n generalizing s with
  | zero =>
    cases hs : next s <;> simp [frontierSum,localDrop,hs]
  | succ n ih =>
    cases hs : next s with
    | none => simp [frontierSum,localDrop,hs]
    | some kids =>
      simp only [frontierSum,hs,ih,Finset.sum_sub_distrib]

theorem frontier_block_drop
    (next : S → Option (A → S)) (potential charge : S → ℝ)
    (h : ∀ s,charge s ≤ localDrop next potential s)
    (n : ℕ) (s : S) :
    (∑ t ∈ range n, frontierSum next charge t s) ≤
      potential s - frontierSum next potential n s := by
  induction n with
  | zero => simp [frontierSum]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hh := frontierSum_mono next charge (localDrop next potential) h n s
    rw [local_drop_frontier_telescope] at hh
    linarith

theorem frontier_risk_nonincrease
    (next : S → Option (A → S)) (risk : S → ℝ)
    (h : ∀ s,0 ≤ localDrop next risk s) (n : ℕ) (s : S) :
    frontierSum next risk (n+1) s ≤ frontierSum next risk n s := by
  have hh := frontierSum_mono next (fun _ => 0) (localDrop next risk) h n s
  have hz (m : ℕ) (z : S) : frontierSum next (fun _ => 0) m z = 0 := by
    induction m generalizing z with
    | zero => rfl
    | succ m ih => cases he : next z <;> simp [frontierSum,he,ih]
  rw [hz,local_drop_frontier_telescope] at hh
  exact sub_nonneg.mp hh

end
end Nightfall.GEv6.LatentProjection
