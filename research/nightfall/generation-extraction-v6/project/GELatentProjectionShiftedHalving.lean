import GELatentProjectionFrontierHalving

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section
variable {S A : Type} [Fintype A]

theorem frontier_shifted_time_law (next : S → Option (A → S))
    (mass phi : S → ℝ) (k n : ℕ) (s : S) :
    (∑ u : Σ t : Fin n, FrontierSlot A (k+t.val),
      slotValue (fun z => mass z * phi z) (frontierAt next (k+u.1.val) u.2 s)/(n:ℝ)) =
      (∑ t ∈ range n, frontierSum next (fun z => mass z*phi z) (k+t) s)/(n:ℝ) := by
  rw [← Finset.sum_div,Fintype.sum_sigma]
  simp_rw [frontier_slot_sum]
  apply congrArg (fun x : ℝ => x / (n:ℝ))
  exact Fin.sum_univ_eq_sum_range
    (fun t => frontierSum next (fun z => mass z*phi z) (k+t) s) n

theorem frontier_shifted_block_drop
    (next : S → Option (A → S)) (potential charge : S → ℝ)
    (h : ∀ s,charge s ≤ localDrop next potential s)
    (k m : ℕ) (s : S) :
    (∑ t ∈ range m, frontierSum next charge (k+t) s) ≤
      frontierSum next potential k s - frontierSum next potential (k+m) s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_succ]
    have hh := frontierSum_mono next charge (localDrop next potential) h (k+m) s
    rw [local_drop_frontier_telescope] at hh
    linarith

/-- Close one stage directly from local paid-read bounds. The two
moments use the same time-history law, weighted by actual branch mass. -/
theorem frontier_stage_halving_from_depth
    (next : S → Option (A → S)) (mass v E J : S → ℝ) (chooseEnergy : S → Bool)
    (p d a b J0 r : ℝ) (k m : ℕ) (s : S)
    (hm : 0 < m) (hp : 1 ≤ p) (hd : 0 ≤ d)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hm0 : ∀ z, 0 ≤ mass z) (hm1 : mass s = 1)
    (hprob : ∀ z kids, next z = some kids → (∑ x,mass (kids x)) = mass z)
    (hv0 : ∀ z, 0 ≤ v z) (hE0 : ∀ z, 0 ≤ E z) (hJ0 : ∀ z, 0 ≤ J z)
    (hs : frontierSum next (fun z => mass z*v z) k s ≤ r)
    (hEs : frontierSum next E k s ≤ d * frontierSum next (fun z => mass z*v z) k s)
    (hJs : frontierSum next J k s ≤ J0)
    (hR : ∀ z,0 ≤ localDrop next (fun y => mass y * v y) z)
    (he : d*r/(a*(r/4)^p) ≤ (m:ℝ))
    (hi : J0/(b*(r/4)^((3:ℝ))) ≤ (m:ℝ))
    (hE : ∀ z, a * (mass z * (if chooseEnergy z then v z else 0)^p) ≤ localDrop next E z)
    (hJ : ∀ z, b * (mass z * (if chooseEnergy z then 0 else v z)^((3:ℝ))) ≤ localDrop next J z) :
    frontierSum next (fun z => mass z * v z) (k+m) s ≤ r/2 := by
  classical
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let K := Σ t : Fin m, FrontierSlot A (k+t.val)
  let H (u : K) := frontierAt next (k+u.1.val) u.2 s
  let w (u : K) := slotValue mass (H u) / (m:ℝ)
  let V (u : K) := slotValue v (H u)
  let C (u : K) := (H u).elim false chooseEnergy
  let R := fun z => mass z * v z
  have havg (phi : S → ℝ) (F : K → ℝ)
      (hf : ∀ u, slotValue mass (H u) * F u =
        slotValue (fun z => mass z * phi z) (H u)) :
      (∑ u,w u * F u) = (∑ t ∈ range m,
        frontierSum next (fun z => mass z * phi z) (k+t) s)/(m:ℝ) := by
    calc
      _ = ∑ u : K, slotValue (fun z => mass z * phi z) (H u)/(m:ℝ) := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp only [w]
        rw [div_mul_eq_mul_div,hf]
      _ = _ := frontier_shifted_time_law next mass phi k m s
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
  have hfinish : frontierSum next R (k+m) s ≤ ∑ u,w u*V u := by
    rw [havg v V (fun u => by cases h : H u <;> simp [V,slotValue,h])]
    apply (le_div_iff₀ hm').mpr
    calc
      _ = ∑ _t ∈ range m, frontierSum next R (k+m) s := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t ht =>
        hanti (Nat.add_le_add_left (Finset.mem_range.mp ht).le k)
  have hcharge (potential phi : S → ℝ) (c cap : ℝ) (hc : 0 < c)
      (hn : ∀ z,0 ≤ potential z) (hs' : frontierSum next potential k s ≤ cap)
      (hl : ∀ z,c*(mass z*phi z) ≤ localDrop next potential z) :
      (∑ t ∈ range m, frontierSum next (fun z => mass z*phi z) (k+t) s)/(m:ℝ)
        ≤ cap/(c*m) := by
    have h := frontier_shifted_block_drop next potential (fun z => c*(mass z*phi z)) hl k m s
    simp_rw [frontier_const_mul] at h
    rw [← Finset.mul_sum] at h
    have hz : 0 ≤ frontierSum next potential (k+m) s := by
      have aux (n : ℕ) (z : S) : 0 ≤ frontierSum next potential n z := by
        induction n generalizing z with
        | zero => exact hn z
        | succ n ih =>
          cases he : next z with
          | none => simpa [frontierSum,he] using hn z
          | some ks => simpa [frontierSum,he] using
              (Finset.sum_nonneg fun x _ => ih (ks x))
      exact aux (k+m) s
    apply (div_le_div_iff₀ hm' (mul_pos hc hm')).mpr
    nlinarith [mul_le_mul_of_nonneg_right (show c*(∑ t ∈ range m,
      frontierSum next (fun z => mass z*phi z) (k+t) s) ≤ cap by linarith) hm'.le]
  apply two_potential_stage_halving w V C p d a b J0 r (frontierSum next R k s)
    (frontierSum next R (k+m) s) m hw0 hw1 hV hp hd ha hb hr hm hs hfinish he hi
  · rw [havg (fun z => (if chooseEnergy z then v z else 0)^p) _ (fun u => by
      cases h : H u <;> simp [C,V,slotValue,h])]
    exact hcharge E _ a _ ha hE0 hEs hE
  · rw [havg (fun z => (if chooseEnergy z then 0 else v z)^((3:ℝ))) _ (fun u => by
      cases h : H u <;> simp [C,V,slotValue,h])]
    exact hcharge J _ b _ hb hJ0 hJs hJ

end
end Nightfall.GEv6.LatentProjection
