import GELatentProjectionPolicyFrontier
import GELatentProjectionStagedHalving

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section
variable {S A : Type} [Fintype A]

/-- Finite slots for each frontier, including a distinct slot for a stopped
history. Unused slots have weight zero. This handles early stopping without
replicating the mass of the stopped history. -/
def FrontierSlot (A : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Unit ⊕ (A × FrontierSlot A n)

instance frontierSlotFintype (A : Type) [Fintype A] :
    (n : ℕ) → Fintype (FrontierSlot A n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
      letI := frontierSlotFintype A n
      inferInstanceAs (Fintype (Unit ⊕ (A × FrontierSlot A n)))

def frontierAt (next : S → Option (A → S)) :
    (n : ℕ) → FrontierSlot A n → S → Option S
  | 0, _, s => some s
  | n+1, Sum.inl _, s => match next s with
    | none => some s
    | some _ => none
  | n+1, Sum.inr (a,u), s => match next s with
    | none => none
    | some kids => frontierAt next n u (kids a)

def slotValue (f : S → ℝ) (z : Option S) : ℝ := z.elim 0 f

theorem frontier_slot_sum (next : S → Option (A → S)) (f : S → ℝ) (n : ℕ) (s : S) :
    (∑ u : FrontierSlot A n, slotValue f (frontierAt next n u s)) =
      frontierSum next f n s := by
  induction n generalizing s with
  | zero =>
    change (∑ u : Unit, slotValue f (frontierAt next 0 u s)) = f s
    simp [frontierAt,slotValue]
  | succ n ih =>
    change (∑ u : Unit ⊕ (A × FrontierSlot A n),
      slotValue f (frontierAt next (n+1) u s)) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    cases h : next s with
    | none => simp [frontierAt,slotValue,frontierSum,h]
    | some ks =>
      simp only [frontierAt,h,frontierSum]
      simp_rw [ih]
      simp [slotValue]

theorem frontier_mass_eq (next : S → Option (A → S)) (mass : S → ℝ)
    (h : ∀ s kids, next s = some kids → (∑ b,mass (kids b)) = mass s)
    (n : ℕ) (s : S) : frontierSum next mass n s = mass s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases he : next s with
    | none => simp [frontierSum,he]
    | some kids => simpa only [frontierSum,he,ih] using h s kids he

/-- Uniform level sampling, then actual Bayes history sampling within that
level. The same finite law can be used for both drift moments. -/
theorem frontier_time_law (next : S → Option (A → S))
    (mass phi : S → ℝ) (n : ℕ) (s : S) :
    (∑ u : Σ t : Fin n, FrontierSlot A t.val,
      slotValue (fun z => mass z * phi z) (frontierAt next u.1.val u.2 s)/(n:ℝ)) =
      (∑ t ∈ range n, frontierSum next (fun z => mass z*phi z) t s)/(n:ℝ) := by
  rw [← Finset.sum_div, Fintype.sum_sigma]
  simp_rw [frontier_slot_sum]
  apply congrArg (fun x : ℝ => x / (n:ℝ))
  first | exact Fin.sum_univ_eq_sum_range (fun t => frontierSum next (fun z => mass z*phi z) t s) n
        | exact Fin.sum_univ_eq_sum_range _
        | exact Fin.sum_univ_eq_sum_range _ _

end
end Nightfall.GEv6.LatentProjection
