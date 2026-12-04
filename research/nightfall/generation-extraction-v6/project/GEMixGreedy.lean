import GEMixCondMean

/-! Lemma 5.5 (`lem:greedy`, greedy progress). Decoded sign vectors are outcomes `ω : Ω` with
coordinates `f a ω ∈ {true, false}` (`Z_a`). A node of the stage-2 tree is represented by
its unnormalized posterior mass `ν` (the joint mass of the node and `Z`); its probability is
`∑ ν` and `L(y) = lossMass ν / ∑ ν`. The greedy rule requests a coordinate of largest
minority mass (deterministic tie-break) and splits `ν` by the answer; at a resolved node the
split is trivial (padding). `layer t ν = E L(Y_t)` (mass-weighted), and
`Hm ν = ∑ negMulLog ν - negMulLog (∑ ν)` is the posterior entropy in nats, mass-weighted.
We prove `r_{t+1} ≤ r_t`, `2 ∑_{t<k} r_t ≤ H₂(Z | X_S) ≤ B`, `r_k ≤ B/(2k)`, and that zero
entropy means every coordinate is already determined. -/

namespace Nightfall.GEv6.Mix
open Finset Real

section Greedy
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (f : ι → Ω → Bool) (pw : ι → ℝ)

/-- Restriction of a node mass to the answer `b` at coordinate `a`. -/
def restrictB (ν : Ω → ℝ) (a : ι) (b : Bool) : Ω → ℝ := fun ω => if f a ω = b then ν ω else 0

/-- Mass of `Z_a = b`. -/
noncomputable def massIf (ν : Ω → ℝ) (a : ι) (b : Bool) : ℝ := ∑ ω, restrictB f ν a b ω

/-- Minority mass of coordinate `a` (`|ν| · m_a`). -/
noncomputable def minority (ν : Ω → ℝ) (a : ι) : ℝ := min (massIf f ν a true) (massIf f ν a false)

/-- `|ν| · L(ν) = ∑_a π_a · minority mass`. -/
noncomputable def lossMass (ν : Ω → ℝ) : ℝ := ∑ a, pw a * minority f ν a

/-- The greedy request: a coordinate of largest minority mass. -/
noncomputable def greedyCoord (ν : Ω → ℝ) : ι :=
  Classical.choose (Finset.exists_max_image Finset.univ (minority f ν) Finset.univ_nonempty)

theorem greedyCoord_max (ν : Ω → ℝ) (a : ι) :
    minority f ν a ≤ minority f ν (greedyCoord f ν) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (minority f ν) Finset.univ_nonempty)).2 a
    (Finset.mem_univ a)

/-- Mass-weighted layer sums `r_t = E L(Y_t)` of the greedy tree below `ν`. -/
noncomputable def layer : ℕ → (Ω → ℝ) → ℝ
  | 0, ν => lossMass f pw ν
  | t + 1, ν => layer t (restrictB f ν (greedyCoord f ν) true) +
      layer t (restrictB f ν (greedyCoord f ν) false)

/-- Mass-weighted posterior entropy (nats). -/
noncomputable def Hm (ν : Ω → ℝ) : ℝ := ∑ ω, negMulLog (ν ω) - negMulLog (∑ ω, ν ω)

/-- Split entropy of masses `x, y` (nats), `= (x+y) h(x/(x+y))`. -/
noncomputable def Sp (x y : ℝ) : ℝ := negMulLog x + negMulLog y - negMulLog (x + y)

variable {f pw}

theorem restrict_nonneg {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (a : ι) (b : Bool) (ω : Ω) :
    0 ≤ restrictB f ν a b ω := by
  unfold restrictB
  split_ifs
  · exact hν ω
  · exact le_rfl

theorem restrict_split (ν : Ω → ℝ) (a : ι) (ω : Ω) :
    ν ω = restrictB f ν a true ω + restrictB f ν a false ω := by
  unfold restrictB
  cases f a ω <;> simp

theorem negMulLog_split (ν : Ω → ℝ) (a : ι) (ω : Ω) :
    negMulLog (ν ω) = negMulLog (restrictB f ν a true ω) + negMulLog (restrictB f ν a false ω) := by
  unfold restrictB
  cases f a ω <;> simp

theorem total_split (ν : Ω → ℝ) (a : ι) :
    ∑ ω, ν ω = massIf f ν a true + massIf f ν a false := by
  unfold massIf
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun ω _ => restrict_split ν a ω)

/-- **Chain rule.** Splitting on any coordinate: `Hm ν = Hm ν_T + Hm ν_F + Sp`. -/
theorem Hm_split (ν : Ω → ℝ) (a : ι) :
    Hm ν = Hm (restrictB f ν a true) + Hm (restrictB f ν a false) +
      Sp (massIf f ν a true) (massIf f ν a false) := by
  unfold Hm Sp
  rw [total_split ν a]
  have h : ∑ ω, negMulLog (ν ω) = ∑ ω, negMulLog (restrictB f ν a true ω) +
      ∑ ω, negMulLog (restrictB f ν a false ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ω _ => negMulLog_split ν a ω)
  rw [h]
  unfold massIf
  ring

/-- `h(q) ≥ 2q ln 2` on `[0, 1/2]`, in homogeneous form. -/
theorem Sp_ge_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : 2 * Real.log 2 * x ≤ Sp x y := by
  set s := x + y with hs
  rcases (show 0 ≤ s by linarith).lt_or_eq with hspos | hs0
  · set a := 2 * x / s with ha
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := by rw [ha, div_le_one hspos]; linarith
    have hc := Real.concaveOn_negMulLog
    have h1 := hc.2 (Set.mem_Ici.mpr (by positivity : (0:ℝ) ≤ s / 2))
      (Set.mem_Ici.mpr (le_refl (0:ℝ))) ha0 (by linarith : 0 ≤ 1 - a) (by ring)
    have h2 := hc.2 (Set.mem_Ici.mpr (by positivity : (0:ℝ) ≤ s / 2))
      (Set.mem_Ici.mpr hspos.le) ha0 (by linarith : 0 ≤ 1 - a) (by ring)
    simp only [smul_eq_mul] at h1 h2
    have ex : a * (s / 2) + (1 - a) * 0 = x := by rw [ha]; field_simp; ring
    have ey : a * (s / 2) + (1 - a) * s = y := by rw [ha]; field_simp; linarith
    rw [ex] at h1
    rw [ey] at h2
    have hhalf : negMulLog (s / 2) = (1 / 2) * negMulLog s + (s / 2) * Real.log 2 := by
      unfold negMulLog
      rw [Real.log_div hspos.ne' (by norm_num : (2:ℝ) ≠ 0)]
      ring
    rw [hhalf, negMulLog_zero] at h1
    rw [hhalf] at h2
    have hax : a * s = 2 * x := by rw [ha]; field_simp
    have key : (a * (1 / 2 * negMulLog s + s / 2 * Real.log 2) + (1 - a) * 0) +
        (a * (1 / 2 * negMulLog s + s / 2 * Real.log 2) + (1 - a) * negMulLog s) =
        negMulLog s + a * s * Real.log 2 := by ring
    have hax2 : a * s * Real.log 2 = 2 * x * Real.log 2 := by rw [hax]
    unfold Sp
    rw [← hs]
    linarith [h1, h2, key, hax2]
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0
    subst hy0
    simp [Sp]

theorem Sp_comm (x y : ℝ) : Sp x y = Sp y x := by
  unfold Sp
  rw [add_comm x y]
  ring

theorem Sp_ge_min {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 2 * Real.log 2 * min x y ≤ Sp x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact Sp_ge_of_le hx h
  · rw [min_eq_right h, Sp_comm]
    exact Sp_ge_of_le hy h

theorem Sp_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ Sp x y := by
  have h := Sp_ge_min hx hy
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 0 ≤ min x y := le_min hx hy
  nlinarith

theorem negMulLog_sum_le (s : Finset Ω) (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) :
    negMulLog (∑ ω ∈ s, ν ω) ≤ ∑ ω ∈ s, negMulLog (ν ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert ω s hω ih =>
    rw [Finset.sum_insert hω, Finset.sum_insert hω]
    have h := Sp_nonneg (hν ω) (Finset.sum_nonneg (fun i _ => hν i) : 0 ≤ ∑ i ∈ s, ν i)
    unfold Sp at h
    linarith

theorem Hm_nonneg {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) : 0 ≤ Hm ν := by
  unfold Hm
  have := negMulLog_sum_le Finset.univ ν hν
  linarith

theorem massIf_nonneg {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω) (a : ι) (b : Bool) :
    0 ≤ massIf f ν a b :=
  Finset.sum_nonneg (fun ω _ => restrict_nonneg hν a b ω)

/-- Splitting a node splits every coordinate's masses. -/
theorem massIf_children (ν : Ω → ℝ) (a c : ι) (b : Bool) :
    massIf f ν c b = massIf f (restrictB f ν a true) c b + massIf f (restrictB f ν a false) c b := by
  unfold massIf
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  unfold restrictB
  cases f a ω <;> cases f c ω <;> cases b <;> simp

theorem min_add_min_le' (a b c d : ℝ) : min a b + min c d ≤ min (a + c) (b + d) :=
  le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    (add_le_add (min_le_right _ _) (min_le_right _ _))

/-- The expected loss does not increase after a split (`E[L(Y_{t+1}) | Y_t] ≤ L(Y_t)`). -/
theorem lossMass_children_le (hpw : ∀ a, 0 ≤ pw a) (ν : Ω → ℝ) (a : ι) :
    lossMass f pw (restrictB f ν a true) + lossMass f pw (restrictB f ν a false) ≤
      lossMass f pw ν := by
  unfold lossMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hpw c)
  unfold minority
  rw [massIf_children ν a c true, massIf_children ν a c false]
  exact min_add_min_le' _ _ _ _

/-- **`r_{t+1} ≤ r_t`.** -/
theorem layer_succ_le (hpw : ∀ a, 0 ≤ pw a) (t : ℕ) :
    ∀ ν : Ω → ℝ, layer f pw (t + 1) ν ≤ layer f pw t ν := by
  induction t with
  | zero =>
    intro ν
    show lossMass f pw (restrictB f ν (greedyCoord f ν) true) +
        lossMass f pw (restrictB f ν (greedyCoord f ν) false) ≤ lossMass f pw ν
    exact lossMass_children_le hpw ν _
  | succ t ih =>
    intro ν
    show layer f pw (t + 1) (restrictB f ν (greedyCoord f ν) true) +
        layer f pw (t + 1) (restrictB f ν (greedyCoord f ν) false) ≤
      layer f pw t (restrictB f ν (greedyCoord f ν) true) +
        layer f pw t (restrictB f ν (greedyCoord f ν) false)
    exact add_le_add (ih _) (ih _)

theorem lossMass_le_greedy (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1) (ν : Ω → ℝ) :
    lossMass f pw ν ≤ minority f ν (greedyCoord f ν) := by
  unfold lossMass
  calc ∑ a, pw a * minority f ν a ≤ ∑ a, pw a * minority f ν (greedyCoord f ν) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (greedyCoord_max f ν a) (hpw a))
    _ = minority f ν (greedyCoord f ν) := by rw [← Finset.sum_mul, hpw1, one_mul]

/-- **Entropy budget.** `2 ln 2 · ∑_{t<k} r_t ≤ Hm ν` for every node mass `ν ≥ 0`. -/
theorem greedy_entropy_budget (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1) (k : ℕ) :
    ∀ ν : Ω → ℝ, (∀ ω, 0 ≤ ν ω) →
      2 * Real.log 2 * ∑ t ∈ Finset.range k, layer f pw t ν ≤ Hm ν := by
  induction k with
  | zero =>
    intro ν hν
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact Hm_nonneg hν
  | succ k ih =>
    intro ν hν
    set a := greedyCoord f ν with ha
    have hsplit : ∑ t ∈ Finset.range (k + 1), layer f pw t ν =
        lossMass f pw ν + (∑ t ∈ Finset.range k, layer f pw t (restrictB f ν a true) +
          ∑ t ∈ Finset.range k, layer f pw t (restrictB f ν a false)) := by
      rw [Finset.sum_range_succ', ← Finset.sum_add_distrib]
      have : ∀ t, layer f pw (t + 1) ν =
          layer f pw t (restrictB f ν a true) + layer f pw t (restrictB f ν a false) :=
        fun t => rfl
      simp only [this]
      have h0 : layer f pw 0 ν = lossMass f pw ν := rfl
      rw [h0]
      ring
    rw [hsplit, Hm_split ν a]
    have hT := ih (restrictB f ν a true) (restrict_nonneg hν a true)
    have hF := ih (restrictB f ν a false) (restrict_nonneg hν a false)
    have hL := lossMass_le_greedy (f := f) hpw hpw1 ν
    rw [← ha] at hL
    have hS := Sp_ge_min (massIf_nonneg (f := f) hν a true) (massIf_nonneg (f := f) hν a false)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold minority at hL
    nlinarith [hT, hF, hL, hS, hl]

/-- **Lemma 5.5 for one stage-1 transcript.** With `B' = Hm ν / ln 2` (bits): `r_{t+1} ≤ r_t`,
`2 ∑_{t<k} r_t ≤ B'`, and `r_k ≤ B'/(2k)`. -/
theorem greedy_progress (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1) (ν : Ω → ℝ)
    (hν : ∀ ω, 0 ≤ ν ω) (k : ℕ) (hk : 1 ≤ k) :
    (∀ t, layer f pw (t + 1) ν ≤ layer f pw t ν) ∧
      2 * ∑ t ∈ Finset.range k, layer f pw t ν ≤ Hm ν / Real.log 2 ∧
      layer f pw k ν ≤ Hm ν / Real.log 2 / (2 * k) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb := greedy_entropy_budget hpw hpw1 k ν hν
  have hsum : 2 * ∑ t ∈ Finset.range k, layer f pw t ν ≤ Hm ν / Real.log 2 := by
    rw [le_div_iff₀ hl]
    linarith
  refine ⟨fun t => layer_succ_le hpw t ν, hsum, ?_⟩
  have hanti : Antitone (fun t => layer f pw t ν) :=
    antitone_nat_of_succ_le (fun t => layer_succ_le hpw t ν)
  have hk' : (k : ℝ) * layer f pw k ν ≤ ∑ t ∈ Finset.range k, layer f pw t ν := by
    calc (k : ℝ) * layer f pw k ν = ∑ _t ∈ Finset.range k, layer f pw k ν := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range k, layer f pw t ν :=
          Finset.sum_le_sum (fun t ht => hanti (le_of_lt (Finset.mem_range.mp ht)))
  have hkpos : (0 : ℝ) < 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hkpos]
  linarith

/-- **Zero entropy.** If `Hm ν = 0`, every coordinate is already determined at `ν`
(no stage-2 reads are needed). -/
theorem zero_entropy_resolved (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω) (h0 : Hm ν = 0) (a : ι) :
    minority f ν a = 0 := by
  have hs := Hm_split (f := f) ν a
  have hT := Hm_nonneg (restrict_nonneg (f := f) hν a true)
  have hF := Hm_nonneg (restrict_nonneg (f := f) hν a false)
  have hS := Sp_ge_min (massIf_nonneg (f := f) hν a true) (massIf_nonneg (f := f) hν a false)
  have hm : 0 ≤ minority f ν a := le_min (massIf_nonneg hν a true) (massIf_nonneg hν a false)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold minority at hm ⊢
  nlinarith

end Greedy

section Conditioning
variable {Ω X : Type} [Fintype Ω] [Fintype X]

theorem log_term_lb {v m N M : ℝ} (hv : 0 ≤ v) (hm : v ≤ m) (hN : v ≤ N) (hM : 0 < M) :
    v - m * N / M ≤ v * (Real.log v - Real.log m - Real.log N + Real.log M) := by
  rcases hv.lt_or_eq with hvpos | hv0
  · have hmpos : 0 < m := lt_of_lt_of_le hvpos hm
    have hNpos : 0 < N := lt_of_lt_of_le hvpos hN
    have hz : 0 < v * M / (m * N) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos hz
    have e : Real.log (v * M / (m * N)) =
        Real.log v - Real.log m - Real.log N + Real.log M := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hvpos.ne' hM.ne',
        Real.log_mul hmpos.ne' hNpos.ne']
      ring
    rw [e] at hlog
    have hinv : (v * M / (m * N))⁻¹ = m * N / (v * M) := by rw [inv_div]
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hvpos.le
    have e2 : v * (1 - m * N / (v * M)) = v - m * N / M := by
      field_simp
    linarith
  · subst hv0
    simp only [zero_sub, zero_mul]
    have : 0 ≤ m * N / M := by
      apply div_nonneg _ hM.le
      exact mul_nonneg hm hN
    linarith

/-- **Conditioning does not increase entropy.** For node masses `ν_x` indexed by stage-1
transcripts `x`, `∑_x Hm ν_x ≤ Hm (∑_x ν_x)`, i.e. `H(Z | X_S) ≤ H(Z)`. -/
theorem Hm_sum_le (ν : X → Ω → ℝ) (hν : ∀ x ω, 0 ≤ ν x ω) :
    ∑ x, Hm (ν x) ≤ Hm (fun ω => ∑ x, ν x ω) := by
  set m : X → ℝ := fun x => ∑ ω, ν x ω with hmdef
  set N : Ω → ℝ := fun ω => ∑ x, ν x ω with hNdef
  set M : ℝ := ∑ x, m x with hMdef
  have hMN : ∑ ω, N ω = M := by
    rw [hMdef, hNdef, hmdef]
    exact Finset.sum_comm
  have hm0 : ∀ x, 0 ≤ m x := fun x => Finset.sum_nonneg (fun ω _ => hν x ω)
  have hvm : ∀ x ω, ν x ω ≤ m x := fun x ω =>
    Finset.single_le_sum (f := fun ω => ν x ω) (fun ω _ => hν x ω) (Finset.mem_univ ω)
  have hvN : ∀ x ω, ν x ω ≤ N ω := fun x ω =>
    Finset.single_le_sum (f := fun x => ν x ω) (fun x _ => hν x ω) (Finset.mem_univ x)
  rcases (Finset.sum_nonneg (fun x _ => hm0 x) : 0 ≤ M).lt_or_eq with hMpos | hM0
  · -- logarithmic form of both sides
    have hlhs : ∑ x, Hm (ν x) = ∑ x, ∑ ω, -(ν x ω * Real.log (ν x ω)) +
        ∑ x, m x * Real.log (m x) := by
      unfold Hm negMulLog
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      simp only [hmdef]
      ring
    have hrhs : Hm (fun ω => ∑ x, ν x ω) = ∑ ω, -(N ω * Real.log (N ω)) + M * Real.log M := by
      unfold Hm negMulLog
      rw [← hMN]
      simp only [hNdef]
      ring
    have hkey : ∑ x, ∑ ω, (ν x ω - m x * N ω / M) ≤
        ∑ x, ∑ ω, ν x ω * (Real.log (ν x ω) - Real.log (m x) - Real.log (N ω) + Real.log M) :=
      Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun ω _ =>
        log_term_lb (hν x ω) (hvm x ω) (hvN x ω) hMpos))
    have hzero : ∑ x, ∑ ω, (ν x ω - m x * N ω / M) = 0 := by
      simp only [Finset.sum_sub_distrib]
      have h1 : ∑ x, ∑ ω, m x * N ω / M = M := by
        simp only [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        have hMne : M ≠ 0 := hMpos.ne'
        rw [← Finset.sum_div, hMN, ← hMdef, mul_div_assoc, div_self hMne, mul_one]
      rw [h1]
      show ∑ x, m x - M = 0
      ring
    have hexpand : ∑ x, ∑ ω, ν x ω * (Real.log (ν x ω) - Real.log (m x) - Real.log (N ω) +
        Real.log M) =
        ∑ x, ∑ ω, ν x ω * Real.log (ν x ω) - ∑ x, m x * Real.log (m x) -
          ∑ ω, N ω * Real.log (N ω) + M * Real.log M := by
      have e1 : ∑ x, ∑ ω, ν x ω * Real.log (m x) = ∑ x, m x * Real.log (m x) := by
        apply Finset.sum_congr rfl; intro x _
        rw [← Finset.sum_mul]
      have e2 : ∑ x, ∑ ω, ν x ω * Real.log (N ω) = ∑ ω, N ω * Real.log (N ω) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ω _
        rw [← Finset.sum_mul]
      have e3 : ∑ x, ∑ ω, ν x ω * Real.log M = M * Real.log M := by
        rw [← hMN]
        simp only [← Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [← e1, ← e2, ← e3]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro ω _
      ring
    rw [hlhs, hrhs]
    have hneg : ∑ x, ∑ ω, -(ν x ω * Real.log (ν x ω)) = -∑ x, ∑ ω, ν x ω * Real.log (ν x ω) := by
      simp only [Finset.sum_neg_distrib]
    have hneg2 : ∑ ω, -(N ω * Real.log (N ω)) = -∑ ω, N ω * Real.log (N ω) := by
      simp only [Finset.sum_neg_distrib]
    rw [hneg, hneg2]
    linarith
  · -- zero total mass: all masses vanish
    have hall : ∀ x ω, ν x ω = 0 := by
      intro x ω
      have hmx : m x = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hm0 x)).mp hM0.symm x
          (Finset.mem_univ x)
        exact this
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hν x ω)).mp hmx ω (Finset.mem_univ ω)
      exact this
    have hN0 : ∀ ω, N ω = 0 := fun ω => by simp [hNdef, hall]
    simp [Hm, hall, hN0]

end Conditioning

section Conditional
variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype X]
variable {f : ι → Ω → Bool} {pw : ι → ℝ}

/-- **Lemma 5.5 (greedy progress).** Stage 2 runs the greedy tree on the posterior of `Z`
given each stage-1 transcript `x` (joint masses `ν x`, total mass one). With
`r_t = ∑_x layer t (ν x) = E L(Y_t)`: `r_{t+1} ≤ r_t`;
`2 ∑_{t<k} r_t ≤ H₂(Z | X_S) ≤ H₂(Z) = B`; and `r_k ≤ B/(2k)`. Here
`H₂(Z | X_S) = ∑_x Hm (ν x) / ln 2` and `B = Hm (∑_x ν x) / ln 2`. -/
theorem lem_greedy (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1) (ν : X → Ω → ℝ)
    (hν : ∀ x ω, 0 ≤ ν x ω) (k : ℕ) (hk : 1 ≤ k) :
    (∀ t, ∑ x, layer f pw (t + 1) (ν x) ≤ ∑ x, layer f pw t (ν x)) ∧
      2 * ∑ t ∈ Finset.range k, ∑ x, layer f pw t (ν x) ≤
        (∑ x, Hm (ν x)) / Real.log 2 ∧
      (∑ x, Hm (ν x)) / Real.log 2 ≤ Hm (fun ω => ∑ x, ν x ω) / Real.log 2 ∧
      ∑ x, layer f pw k (ν x) ≤ Hm (fun ω => ∑ x, ν x ω) / Real.log 2 / (2 * k) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono : ∀ t, ∑ x, layer f pw (t + 1) (ν x) ≤ ∑ x, layer f pw t (ν x) :=
    fun t => Finset.sum_le_sum (fun x _ => layer_succ_le hpw t (ν x))
  have hbud : 2 * Real.log 2 * ∑ t ∈ Finset.range k, ∑ x, layer f pw t (ν x) ≤
      ∑ x, Hm (ν x) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => greedy_entropy_budget hpw hpw1 k (ν x) (hν x))
  have hcond := Hm_sum_le ν hν
  have h2 : 2 * ∑ t ∈ Finset.range k, ∑ x, layer f pw t (ν x) ≤
      (∑ x, Hm (ν x)) / Real.log 2 := by
    rw [le_div_iff₀ hl]
    linarith
  have h3 : (∑ x, Hm (ν x)) / Real.log 2 ≤ Hm (fun ω => ∑ x, ν x ω) / Real.log 2 :=
    div_le_div_of_nonneg_right hcond hl.le
  refine ⟨hmono, h2, h3, ?_⟩
  have hanti : Antitone (fun t => ∑ x, layer f pw t (ν x)) := antitone_nat_of_succ_le hmono
  have hk' : (k : ℝ) * ∑ x, layer f pw k (ν x) ≤
      ∑ t ∈ Finset.range k, ∑ x, layer f pw t (ν x) := by
    calc (k : ℝ) * ∑ x, layer f pw k (ν x) =
          ∑ _t ∈ Finset.range k, ∑ x, layer f pw k (ν x) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range k, ∑ x, layer f pw t (ν x) :=
          Finset.sum_le_sum (fun t ht => hanti (le_of_lt (Finset.mem_range.mp ht)))
  have hkpos : (0 : ℝ) < 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hkpos]
  have := le_trans h2 h3
  nlinarith

end Conditional

end Nightfall.GEv6.Mix
