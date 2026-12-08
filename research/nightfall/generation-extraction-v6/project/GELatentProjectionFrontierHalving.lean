import GELatentProjectionFrontierLaw

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section
variable {S A : Type} [Fintype A]

theorem frontier_const_mul (next : S → Option (A → S)) (f : S → ℝ) (a : ℝ)
    (n : ℕ) (s : S) :
    frontierSum next (fun z => a * f z) n s = a * frontierSum next f n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => cases he : next s <;> simp [frontierSum,he,ih,Finset.mul_sum]

/-- Close one stage directly from local paid-read bounds. The two
moments use the same time-history law, weighted by actual branch mass. -/
theorem frontier_stage_halving
    (next : S → Option (A → S)) (mass v E J : S → ℝ) (chooseEnergy : S → Bool)
    (p d a b J0 r : ℝ) (m : ℕ) (s : S)
    (hm : 0 < m) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hm0 : ∀ z, 0 ≤ mass z) (hm1 : mass s = 1)
    (hprob : ∀ z kids, next z = some kids → (∑ x,mass (kids x)) = mass z)
    (hv0 : ∀ z, 0 ≤ v z) (hE0 : ∀ z, 0 ≤ E z) (hJ0 : ∀ z, 0 ≤ J z)
    (hs : mass s * v s ≤ r) (hEs : E s ≤ d * (mass s * v s)) (hJs : J s ≤ J0)
    (hR : ∀ z,0 ≤ localDrop next (fun y => mass y * v y) z)
    (he : d*r/(a*(r/4)^p) ≤ (m:ℝ))
    (hi : J0/(b*(r/4)^((3:ℝ))) ≤ (m:ℝ))
    (hE : ∀ z, a * (mass z * (if chooseEnergy z then v z else 0)^p) ≤ localDrop next E z)
    (hJ : ∀ z, b * (mass z * (if chooseEnergy z then 0 else v z)^((3:ℝ))) ≤ localDrop next J z) :
    frontierSum next (fun z => mass z * v z) m s ≤ r/2 := by
  classical
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let K := Σ t : Fin m, FrontierSlot A t.val
  let H (u : K) := frontierAt next u.1.val u.2 s
  let w (u : K) := slotValue mass (H u) / (m:ℝ)
  let V (u : K) := slotValue v (H u)
  let C (u : K) := (H u).elim false chooseEnergy
  let R := fun z => mass z * v z
  have havg (phi : S → ℝ) (F : K → ℝ)
      (hf : ∀ u, slotValue mass (H u) * F u =
        slotValue (fun z => mass z * phi z) (H u)) :
      (∑ u,w u * F u) = (∑ t ∈ range m,
        frontierSum next (fun z => mass z * phi z) t s)/(m:ℝ) := by
    calc
      _ = ∑ u : K, slotValue (fun z => mass z * phi z) (H u)/(m:ℝ) := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp only [w]
        rw [div_mul_eq_mul_div,hf]
      _ = _ := frontier_time_law next mass phi m s
  have hw0 : ∀ u,0 ≤ w u := by
    intro u
    unfold w
    apply div_nonneg _ hm'.le
    cases h : H u with
    | none => simp [slotValue,h]
    | some z => simpa [slotValue,h] using hm0 z
  have hw1 : ∑ u,w u=1 := by
    have hh := havg (fun _ => 1) (fun _ => 1) (fun u => by
      cases h : H u <;> simp [slotValue,h])
    simp only [mul_one,frontier_mass_eq next mass hprob,hm1] at hh
    rw [hh]
    simp [hm'.ne']
  have hV : ∀ u,0 ≤ V u := by
    intro u
    cases h : H u with
    | none => simp [V,slotValue,h]
    | some z => simpa [V,slotValue,h] using hv0 z
  have hanti : Antitone (fun n => frontierSum next R n s) :=
    antitone_nat_of_succ_le (fun n => frontier_risk_nonincrease next R hR n s)
  have hfinish : frontierSum next R m s ≤ ∑ u,w u*V u := by
    rw [havg v V (fun u => by cases h : H u <;> simp [V,slotValue,h])]
    apply (le_div_iff₀ hm').mpr
    calc
      _ = ∑ _t ∈ range m, frontierSum next R m s := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t ht =>
        hanti (Finset.mem_range.mp ht).le
  have hcharge (potential phi : S → ℝ) (c cap : ℝ) (hc : 0 < c)
      (hn : ∀ z,0 ≤ potential z) (hs' : potential s ≤ cap)
      (hl : ∀ z,c*(mass z*phi z) ≤ localDrop next potential z) :
      (∑ t ∈ range m, frontierSum next (fun z => mass z*phi z) t s)/(m:ℝ)
        ≤ cap/(c*m) := by
    have h := frontier_block_drop next potential (fun z => c*(mass z*phi z)) hl m s
    simp_rw [frontier_const_mul] at h
    rw [← Finset.mul_sum] at h
    have hz : 0 ≤ frontierSum next potential m s := by
      have aux (n : ℕ) (z : S) : 0 ≤ frontierSum next potential n z := by
        induction n generalizing z with
        | zero => exact hn z
        | succ n ih =>
          cases he : next z with
          | none => simpa [frontierSum,he] using hn z
          | some ks => simpa [frontierSum,he] using
              (Finset.sum_nonneg fun x _ => ih (ks x))
      exact aux m s
    apply (div_le_div_iff₀ hm' (mul_pos hc hm')).mpr
    nlinarith [mul_le_mul_of_nonneg_right (show c*(∑ t ∈ range m,
      frontierSum next (fun z => mass z*phi z) t s) ≤ cap by linarith) hm'.le]
  apply two_potential_stage_halving w V C p d a b J0 r (R s)
    (frontierSum next R m s) m hw0 hw1 hV hp hd ha hb hr hm hs hfinish he hi
  · rw [havg (fun z => (if chooseEnergy z then v z else 0)^p) _ (fun u => by
      cases h : H u <;> simp [C,V,slotValue,h])]
    exact hcharge E _ a _ ha hE0 hEs hE
  · rw [havg (fun z => (if chooseEnergy z then 0 else v z)^((3:ℝ))) _ (fun u => by
      cases h : H u <;> simp [C,V,slotValue,h])]
    exact hcharge J _ b _ hb hJ0 hJs hJ

end
end Nightfall.GEv6.LatentProjection
