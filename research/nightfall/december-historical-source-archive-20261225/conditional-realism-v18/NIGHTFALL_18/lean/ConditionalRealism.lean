import Mathlib

/-!
Machine-checked parts of "Conditional Realism".

* `closed_iff`                 closure = autonomy + agreement
* `autonomy_not_enough`, `agreement_not_enough`          neither half can be dropped
* `core_invariant`, `core_agreement`, `core_autonomy`, `core_universal`   the closure theorem
* `boost_defect_sq`, `boost_decoder`                     sharp decoder for the momentum density
* `einstein_from_neighbours`                             vanishing for an observer and its neighbours forces Q = -Q00 eta
* `kinetic_selection`                                    the metric entry fixes the kinetic form
* `clock_core_*`, `no_state_with_cnumber`                several quantum clocks
* `disk_response`, `metric_from_information`             radial derivative of the disk entropy
* `energy_composition`, `one_quantum`                    exact back-reaction of the energies
* `finite_closed_record_reversible`                      no arrow of time in a finite closed record
* `sharp_effect_constant`                                a sharp classical response does not depend on matter
* `response_requires_noise`                              a classical metric that responds disturbs matter
* `closed_noise_weight`, `closed_stress_noise`           noise compatible with the order of clocks is scalar
* `classical_metric_response`                            a classical metric responds at most to the trace
* `least_heat`                                           heat of two masses under classical gravity
* `edge_completion`, `common_phase_region`               the exact region of classical visibilities
* `only_equal_advances`                                  one-sided noise at threshold
* `same_speed`, `lengths_suffice`                        closure, or lengths alone, force one speed (Theorem 7.1)
* `tilt_invariant`, `metric_of_events`, `signature`      the metric of events does not depend on the instant (Theorem 7.1)
* `perfect_fluid`                                        the clocks balance geometry and matter as a perfect fluid (Theorem 7.2)
* `energy_of_motion`                                     E^2 = E0^2 + c^2 p^2 (Corollary 7.3)
* `rest_weight_needs_speed`, `no_smooth_evolution`       why spacetime is Lorentzian (Proposition 7.5)
* `same_speed_matrix`                                    one speed for several fields with matrices of couplings
* `sound_fold`                                           density and speed of the clocks against their energy and momentum (Proposition 7.5(c))
* `tilt_of_lapse`, `weighted_clocks`                     noise and clocks with weight (Proposition 13.7)
* `matter_wave`                                          a clock with weight as a matter wave (Corollary 14.7(a))
* `clock_potential`, `clock_sound`, `convex_sound`       one convex potential for every equation of state (Corollary 14.7(b))
* `concave_grows`                                        sound faster than light would need a field with growing waves
* `no_frame_independent_rate`                            no finite distribution of energy is the same in all frames (Theorem 13.5(b))
* `region_ellipse`, `one_bit`, `all_reached`             closed form of the visibility region and the protocol that fills it (Theorem 15.2)
* `boost_response`                                       a symmetric tensor read by three boosts
* `exchange`                                             exchange of left and right multiplication
* `deformed_exact`                                       exact at order zero implies exact at all orders
* `slice_evolution`                                      evolution between instants that generate everything
* `tilt_is_a_number`, `no_hidden_order`                 commuting advances have a metric; recorded lengths alone decide (Proposition 6.4, Theorem 7.1)
* `curvForm_square`, `curvForm_injective`                the form (6.15) vanishes on two equal squares and determines its matrix (Theorem 6.5)
* `three_squares`, `four_form_polarization`              four squares chosen from three must repeat (Theorem 6.5)
* `einstein_kinetic`                                     the kinetic term of Einstein's law from the quadratic Lagrangian (Theorem 6.5)
* `one_constant`, `rest_energy_over_inertia`             one constant for gravity, matter and clocks, and c^2 = E0/m (Theorem 7.1)
* `fluid_is_scalar`                                      pressure and enthalpy of the clocks are the same on all instants (Theorem 7.2)
-/

namespace ConditionalRealism

/-! ### Closure -/

structure Realization (I : Type) where
  X : I → Type
  Y : I → Type
  P : I → I → Type
  one : ∀ i, P i i
  comp : ∀ {i j k}, P j k → P i j → P i k
  U : ∀ {i j}, P i j → X i → X j
  U_one : ∀ i x, U (one i) x = x
  U_comp : ∀ {i j k} (b : P j k) (a : P i j) x, U (comp b a) x = U b (U a x)
  D : ∀ i, X i → Y i

variable {I : Type} (R : Realization I)

/-- `D ∘ U_γ = Ũ_{ji} ∘ D` with an induced evolution that depends only on the two instants. -/
def Closed : Prop :=
  ∃ V : ∀ i j, Set.range (R.D i) → R.Y j,
    ∀ {i j} (γ : R.P i j) (x : R.X i), R.D j (R.U γ x) = V i j ⟨R.D i x, x, rfl⟩

def Autonomy : Prop := ∀ {i j} (γ : R.P i j) (x y : R.X i), R.D i x = R.D i y → R.D j (R.U γ x) = R.D j (R.U γ y)
def Agreement : Prop := ∀ {i j} (γ γ' : R.P i j) (x : R.X i), R.D j (R.U γ x) = R.D j (R.U γ' x)

theorem closed_iff [∀ j, Nonempty (R.Y j)] : Closed R ↔ Autonomy R ∧ Agreement R := by
  classical
  constructor
  · rintro ⟨V, hV⟩
    refine ⟨fun γ x y h => ?_, fun γ γ' x => ?_⟩
    · rw [hV γ x, hV γ y]; congr 1; exact Subtype.ext h
    · rw [hV γ x, hV γ' x]
  · rintro ⟨ha, hg⟩
    refine ⟨fun i j y => if h : Nonempty (R.P i j) then R.D j (R.U h.some y.2.choose) else Classical.arbitrary _, ?_⟩
    intro i j γ x
    have hne : Nonempty (R.P i j) := ⟨γ⟩
    simp only [hne, dite_true]
    have hx := (⟨x, rfl⟩ : ∃ z, R.D i z = R.D i x).choose_spec
    rw [hg γ hne.some x]
    exact ha _ _ _ hx.symm

/-- one instant, a bit that may be flipped: autonomous, but the processes disagree -/
def flipBit : Realization Unit where
  X _ := Bool
  Y _ := Bool
  P _ _ := Bool
  one _ := false
  comp b a := xor b a
  U b x := xor b x
  U_one := by intro _ x; cases x <;> rfl
  U_comp := by intro _ _ _ b a x; cases b <;> cases a <;> cases x <;> rfl
  D _ x := x

theorem autonomy_not_enough : Autonomy flipBit ∧ ¬ Closed flipBit := by
  have : ∀ j, Nonempty (flipBit.Y j) := fun _ => ⟨true⟩
  refine ⟨fun γ x y h => by have h' : x = y := h; rw [h'], fun h => ?_⟩
  have h' : (false : Bool) = true := ((closed_iff flipBit).1 h).2 (i := ()) (j := ()) false true false
  exact Bool.false_ne_true h'

/-- two instants, a bit that is recorded only at the later one: the processes agree, but the record is not autonomous -/
def lateBit : Realization Bool where
  X _ := Bool
  Y _ := Bool
  P i j := PLift (i ≤ j)
  one i := ⟨le_refl i⟩
  comp b a := ⟨le_trans a.down b.down⟩
  U _ x := x
  U_one _ _ := rfl
  U_comp _ _ _ := rfl
  D i x := if i then x else true

theorem agreement_not_enough : Agreement lateBit ∧ ¬ Closed lateBit := by
  have : ∀ j, Nonempty (lateBit.Y j) := fun _ => ⟨true⟩
  refine ⟨fun _ _ _ => rfl, fun h => ?_⟩
  have h' : (true : Bool) = false := ((closed_iff lateBit).1 h).1 (i := false) (j := true) ⟨by decide⟩ true false rfl
  exact Bool.false_ne_true h'.symm

/-- realizations on which every process between the same instants keeps giving the same record -/
def core (i : I) : Set (R.X i) :=
  {x | ∀ {j k l} (a : R.P i j) (γ γ' : R.P j k) (b : R.P k l),
    R.D l (R.U b (R.U γ (R.U a x))) = R.D l (R.U b (R.U γ' (R.U a x)))}

/-- realizations with the same record now and after every process -/
def Same {i : I} (x y : R.X i) : Prop := ∀ {j} (a : R.P i j), R.D j (R.U a x) = R.D j (R.U a y)

theorem core_invariant {i j : I} (γ : R.P i j) {x : R.X i} (hx : x ∈ core R i) : R.U γ x ∈ core R j := by
  intro k l m a δ δ' b
  have := hx (R.comp a γ) δ δ' b
  simpa [R.U_comp] using this

theorem core_agreement {i j : I} (γ γ' : R.P i j) {x : R.X i} (hx : x ∈ core R i) :
    Same R (R.U γ x) (R.U γ' x) := by
  intro k b
  have := hx (R.one i) γ γ' b
  simpa [R.U_one] using this

theorem core_autonomy {i j : I} (γ : R.P i j) {x y : R.X i} (h : Same R x y) : Same R (R.U γ x) (R.U γ y) := by
  intro k b
  have := h (R.comp b γ)
  simpa [R.U_comp] using this

/-- any other way of closing the theory lives inside the core and records at least as much -/
theorem core_universal (X' : ∀ i, Set (R.X i)) (hX : ∀ {i j} (γ : R.P i j) x, x ∈ X' i → R.U γ x ∈ X' j)
    {Y' : I → Type} (D' : ∀ i, R.X i → Y' i)
    (hD : ∀ i x y, x ∈ X' i → y ∈ X' i → D' i x = D' i y → R.D i x = R.D i y)
    (V : ∀ i j, Y' i → Y' j) (hV : ∀ {i j} (γ : R.P i j) x, x ∈ X' i → D' j (R.U γ x) = V i j (D' i x)) (i : I) :
    X' i ⊆ core R i ∧ ∀ x ∈ X' i, ∀ y ∈ X' i, D' i x = D' i y → Same R x y := by
  constructor
  · intro x hx j k l a γ γ' b
    have h1 := hX a x hx
    apply hD _ _ _ (hX b _ (hX γ _ h1)) (hX b _ (hX γ' _ h1))
    rw [hV b _ (hX γ _ h1), hV b _ (hX γ' _ h1), hV γ _ h1, hV γ' _ h1]
  · intro x hx y hy h j a
    apply hD _ _ _ (hX a x hx) (hX a y hy)
    rw [hV a x hx, hV a y hy, h]

/-! ### Decoders -/

open Matrix in
theorem boost_defect_sq (d : Fin 3 → ℝ) :
    ∑ k : Fin 3, ∑ i, ∑ j, (((if i = k then 1 else 0) * d j + (if j = k then 1 else 0) * d i) / 2) ^ 2 = 2 * ∑ i, d i ^ 2 := by
  simp [Fin.sum_univ_three]; ring

theorem boost_decoder (d : Fin 3 → ℝ) (i : Fin 3) :
    (1 / 2 : ℝ) * ∑ k : Fin 3, ((if i = k then 1 else 0) * d k + (if k = k then 1 else 0) * d i) / 2 = d i := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- time component first, `eta = diag(-1,1,1,1)`, spatial block and mixed components of a symmetric residual -/
theorem einstein_from_neighbours (a : ℝ) (v : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hv : ∀ i, v i = 0) (hS : ∀ i j, S i j + a * (if i = j then 1 else 0) = 0) :
    ∃ l : ℝ, a = -l ∧ (∀ i, v i = 0) ∧ ∀ i j, S i j = l * (if i = j then 1 else 0) :=
  ⟨-a, by ring, hv, fun i j => by linarith [hS i j]⟩

theorem einstein_residual_bound (a : ℝ) (v : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ l : ℝ, (a + l) ^ 2 + 2 * ∑ i, v i ^ 2 + ∑ i, ∑ j, (S i j - l * (if i = j then 1 else 0)) ^ 2
      = 2 * ∑ i, v i ^ 2 + ∑ i, ∑ j, (S i j + a * (if i = j then 1 else 0)) ^ 2 := by
  refine ⟨-a, ?_⟩
  have h : ∀ i j, S i j - -a * (if i = j then 1 else 0) = S i j + a * (if i = j then 1 else 0) := by intro i j; ring
  simp only [h]; ring

/-! ### Selection of the kinetic form -/

theorem kinetic_selection (s t : ℝ)
    (h : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm → s • A + (t * A.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = A) : s = 1 ∧ t = 0 := by
  have h1 := h (Matrix.diagonal ![1, -1, 0]) (Matrix.isSymm_diagonal _)
  have h2 := h 1 Matrix.isSymm_one
  have e1 := congrFun (congrFun h1 0) 0
  have e2 := congrFun (congrFun h2 0) 0
  simp [Matrix.trace, Fin.sum_univ_three] at e1 e2
  constructor <;> linarith

/-! ### Several quantum clocks -/

section Clocks
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] (h : ι → Module.End K V)

/-- vectors on which every commutator vanishes after any sequence of clock energies -/
def clockCore : Submodule K V where
  carrier := {v | ∀ w : List ι, ∀ i j, (h i * h j - h j * h i) ((w.map h).prod v) = 0}
  zero_mem' := by intro w i j; simp
  add_mem' := by intro a b ha hb w i j; simp only [map_add, ha w i j, hb w i j, add_zero]
  smul_mem' := by intro c a ha w i j; simp only [map_smul, ha w i j, smul_zero]

theorem clock_core_invariant (k : ι) {v : V} (hv : v ∈ clockCore h) : h k v ∈ clockCore h := by
  intro w i j
  have := hv (w ++ [k]) i j
  simpa [List.map_append, List.prod_append] using this

theorem clock_core_commutes {v : V} (hv : v ∈ clockCore h) (i j : ι) : h i (h j v) = h j (h i v) := by
  have := hv [] i j
  simpa [sub_eq_zero] using this

theorem clock_core_largest (W : Submodule K V) (hW : ∀ k, ∀ v ∈ W, h k v ∈ W)
    (hc : ∀ i j, ∀ v ∈ W, h i (h j v) = h j (h i v)) : W ≤ clockCore h := by
  intro v hv w i j
  have hmem : ∀ w : List ι, (w.map h).prod v ∈ W := by
    intro w; induction w with
    | nil => simpa using hv
    | cons a w ih => simpa [List.prod_cons] using hW a _ ih
  simp [hc i j _ (hmem w)]

theorem no_state_with_cnumber (i j : ι) (c : K) (hc : c ≠ 0) (hij : h i * h j - h j * h i = c • 1) : clockCore h = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have := hv [] i j
  rw [hij] at this
  simpa [hc] using this
end Clocks

/-! ### Geometry from information -/

open MeasureTheory intervalIntegral in
theorem disk_response (e : ℝ → ℝ) (he : Continuous e) (R : ℝ) :
    HasDerivAt (fun R => ∫ r in (0:ℝ)..R, (R ^ 2 - r ^ 2) / 2 * e r) (R * ∫ r in (0:ℝ)..R, e r) R := by
  have h1 : HasDerivAt (fun R => ∫ r in (0:ℝ)..R, e r) (e R) R :=
    intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable _ _) (he.stronglyMeasurableAtFilter _ _) he.continuousAt
  have hc : Continuous fun r => r ^ 2 * e r := by fun_prop
  have h2 : HasDerivAt (fun R => ∫ r in (0:ℝ)..R, r ^ 2 * e r) (R ^ 2 * e R) R :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h3 : HasDerivAt (fun R : ℝ => R ^ 2 / 2) R R := by
    have := (hasDerivAt_pow 2 R).div_const 2
    simpa using this
  have h4 := (h3.mul h1).sub (h2.div_const 2)
  have hf : (fun R => ∫ r in (0:ℝ)..R, (R ^ 2 - r ^ 2) / 2 * e r)
      = fun R => R ^ 2 / 2 * (∫ r in (0:ℝ)..R, e r) - (∫ r in (0:ℝ)..R, r ^ 2 * e r) / 2 := by
    funext R
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr; intro r _; simp only; ring
    · exact ((continuous_const.mul he)).intervalIntegrable _ _
    · exact (hc.div_const 2).intervalIntegrable _ _
  rw [hf]
  convert h4 using 1
  ring

/-- `T S = 2 pi int (R^2-r^2)/2 rho + (pi/2) int phi` with `rho, phi` radial densities (already multiplied by `2 pi r`):
its derivative is `R` times `2 pi` the enclosed energy plus the boundary value. -/
theorem metric_from_information (rho phi : ℝ → ℝ) (hr : Continuous rho) (hp : Continuous phi) (R : ℝ) :
    HasDerivAt (fun R => 2 * Real.pi * (∫ r in (0:ℝ)..R, (R ^ 2 - r ^ 2) / 2 * rho r) + Real.pi / 2 * ∫ r in (0:ℝ)..R, phi r)
      (2 * Real.pi * (R * ∫ r in (0:ℝ)..R, rho r) + Real.pi / 2 * phi R) R :=
  ((disk_response rho hr R).const_mul _).add
    ((intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _) (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt).const_mul _)

/-! ### Energies in the solved sector -/

noncomputable def H (g x : ℝ) : ℝ := (1 - Real.exp (-(4 * g * x))) / (4 * g)

theorem energy_composition (g x y : ℝ) (hg : g ≠ 0) : H g (x + y) = H g x + H g y - 4 * g * H g x * H g y := by
  unfold H
  have : Real.exp (-(4 * g * (x + y))) = Real.exp (-(4 * g * x)) * Real.exp (-(4 * g * y)) := by rw [← Real.exp_add]; ring_nf
  rw [this]; field_simp; ring

theorem one_quantum (g x w : ℝ) (hg : g ≠ 0) : H g (x + w) - H g x = Real.exp (-(4 * g * x)) * H g w := by
  unfold H
  have : Real.exp (-(4 * g * (x + w))) = Real.exp (-(4 * g * x)) * Real.exp (-(4 * g * w)) := by rw [← Real.exp_add]; ring_nf
  rw [this]; field_simp; ring

theorem energy_bounded (g x : ℝ) (hg : 0 < g) : H g x < 1 / (4 * g) := by
  unfold H
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith [Real.exp_pos (-(4 * g * x))]

/-! ### No arrow of time in a finite closed record -/

theorem finite_closed_record_reversible {K A : Type} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (α : A →ₗ[K] A) (hα : Function.Injective α) : Function.Bijective α :=
  ⟨hα, LinearMap.injective_iff_surjective.mp hα⟩

/-! ### Quantum matter with a classical geometry -/

/-- An effect that is sharp on every pure state has the same value on all of them. -/
theorem sharp_effect_constant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (hr : 1 < Module.rank ℝ H)
    (E : H →L[ℂ] H) (h : ∀ ψ : H, ‖ψ‖ = 1 → (inner ℂ ψ (E ψ)).re = 0 ∨ (inner ℂ ψ (E ψ)).re = 1)
    {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : (inner ℂ ψ (E ψ)).re = (inner ℂ φ (E φ)).re := by
  have hc : Continuous fun ψ : H => (inner ℂ ψ (E ψ)).re :=
    Complex.continuous_re.comp (continuous_id.inner E.continuous)
  have hs : IsPreconnected (Metric.sphere (0 : H) 1) := isPreconnected_sphere hr 0 1
  have hi := (hs.image _ hc.continuousOn).ordConnected
  have key : ∀ a b : H, ‖a‖ = 1 → ‖b‖ = 1 → (inner ℂ a (E a)).re = 0 → (inner ℂ b (E b)).re = 1 → False := by
    intro a b ha hb h0 h1
    have hm := hi.out ⟨a, by simpa using ha, h0⟩ ⟨b, by simpa using hb, h1⟩
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    obtain ⟨c, hc1, hc2⟩ := hm
    have hc2' : (inner ℂ c (E c)).re = 1 / 2 := hc2
    rcases h c (by simpa using hc1) with h' | h' <;> rw [h'] at hc2' <;> norm_num at hc2'
  rcases h ψ hψ with a | a <;> rcases h φ hφ with b | b
  · rw [a, b]
  · exact (key ψ φ hψ hφ a b).elim
  · exact (key φ ψ hφ hψ b a).elim
  · rw [a, b]

/-- The two unmeasured corners can be completed if and only if `P + Q ≤ 2`. -/
theorem edge_completion {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ P ^ 2 ≤ (1 + x) * (1 + y) ∧ Q ^ 2 ≤ (1 - x) * (1 - y)) ↔ P + Q ≤ 2 := by
  constructor
  · rintro ⟨x, y, hx, hy, h1, h2⟩
    rw [abs_le] at hx hy
    have a : P ≤ 1 + (x + y) / 2 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x - y)]) (by linarith) |>.2
    have b : Q ≤ 1 - (x + y) / 2 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x - y)]) (by linarith) |>.2
    linarith
  · intro h
    have hx : |(P - Q) / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    exact ⟨(P - Q) / 2, (P - Q) / 2, hx, hx, by nlinarith, by nlinarith⟩

/-- For a common phase, with `s = sin² (θ/2)`, the region has a product form. -/
theorem common_phase_region {v w s : ℝ} (hv : v ≤ 1) (hw : w ≤ 1) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w) (hs : 0 ≤ s) :
    v + w + Real.sqrt ((v - w) ^ 2 + 4 * v * w * s) ≤ 2 ↔ v * w * s ≤ (1 - v) * (1 - w) := by
  have h : 0 ≤ 2 - v - w := by linarith
  have e : v + w + Real.sqrt ((v - w) ^ 2 + 4 * v * w * s) ≤ 2 ↔
      Real.sqrt ((v - w) ^ 2 + 4 * v * w * s) ≤ 2 - v - w := by constructor <;> intro h <;> linarith
  rw [e, Real.sqrt_le_left h]
  constructor <;> intro h <;> nlinarith

/-- At the least noise for equal advances, noise on the advancing clock alone allows only equal advances. -/
theorem only_equal_advances {s t v w b : ℝ} (hb : 0 < b) (h : v * w = b ^ 2) :
    b ^ 2 * (s + t) ^ 2 / 4 ≤ s * t * (v * w) ↔ s = t := by
  rw [h]
  constructor
  · intro h'
    have : b ^ 2 * (s - t) ^ 2 ≤ 0 := by nlinarith
    have h2 : (s - t) ^ 2 ≤ 0 := by
      by_contra hn
      have := mul_pos (pow_pos hb 2) (not_le.mp hn)
      linarith
    have h3 : s - t = 0 := by simpa using le_antisymm h2 (sq_nonneg _)
    linarith
  · rintro rfl; nlinarith

section NotClassical
open Finset Matrix

/-! ### The metric is not classical -/

/-- Noise that is unchanged by a tilt has no part of nonzero weight.  `X` is the change under a tilt,
`ℓ k` are the noise operators, and `f` reads off a component of weight `c`. -/
theorem closed_noise_weight {κ V : Type} [Fintype κ] [AddCommGroup V] [Module ℝ V] (X : V →ₗ[ℝ] V) (ℓ : κ → V)
    (h : ∀ f : V →ₗ[ℝ] ℝ, ∑ k, (f (X (ℓ k)) * f (ℓ k) + f (ℓ k) * f (X (ℓ k))) = 0)
    (f : V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) (hf : ∀ v, f (X v) = c * f v) (k : κ) : f (ℓ k) = 0 := by
  have h1 := h f
  have h2 : ∑ k, (f (ℓ k)) ^ 2 = 0 := by
    have : ∑ k, (f (X (ℓ k)) * f (ℓ k) + f (ℓ k) * f (X (ℓ k))) = 2 * c * ∑ k, (f (ℓ k)) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [hf]; ring
    rw [this] at h1
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact absurd h3 (by simpa using hc)
    · exact h3
  exact pow_eq_zero_iff two_ne_zero |>.mp
    ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (f (ℓ k))).mp h2 k (mem_univ k))

/-- Generators of a tilt in the three directions, on four-component vectors. -/
def boostK : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]]

/-- The change under a tilt of the coefficients `M` of the density `∑ M μ ν * T μ ν`. -/
def tilt (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.mulLeft ℝ (boostK i) + LinearMap.mulRight ℝ (boostK i)

def lightlike (n : Fin 3 → ℝ) : Fin 4 → ℝ := ![1, n 0, n 1, n 2]

/-- The component of the coefficients along the light ray `(1, n)`. -/
def ray (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ where
  toFun M := lightlike n ⬝ᵥ (M *ᵥ lightlike n)
  map_add' M N := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c M := by simp [Matrix.smul_mulVec, dotProduct_smul]

def tiltAlong (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, n 0, n 1, n 2; n 0, 0, 0, 0; n 1, 0, 0, 0; n 2, 0, 0, 0]

theorem tiltAlong_eq (n : Fin 3 → ℝ) : tiltAlong n = ∑ i, n i • boostK i := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [tiltAlong, boostK, Fin.sum_univ_three]

theorem ray_tilt (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ray n ((∑ i, n i • tilt i) M) = 2 * ray n M := by
  have e : (∑ i, n i • tilt i) M = tiltAlong n * M + M * tiltAlong n := by
    rw [tiltAlong_eq]
    simp [tilt, Fin.sum_univ_three, add_mul, mul_add, LinearMap.add_apply]
    abel
  have k1 : tiltAlong n *ᵥ lightlike n = lightlike n := by
    ext a; fin_cases a <;> simp [tiltAlong, lightlike, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linarith
  have k2 : lightlike n ᵥ* tiltAlong n = lightlike n := by
    ext a; fin_cases a <;> simp [tiltAlong, lightlike, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    linarith
  rw [e, map_add]
  show lightlike n ⬝ᵥ ((tiltAlong n * M) *ᵥ lightlike n) + lightlike n ⬝ᵥ ((M * tiltAlong n) *ᵥ lightlike n)
    = 2 * (lightlike n ⬝ᵥ (M *ᵥ lightlike n))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, k1, Matrix.dotProduct_mulVec (lightlike n) (tiltAlong n), k2]
  ring

theorem closed_noise_ray {κ : Type} [Fintype κ] (M : κ → Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ i, ∀ f g : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ, ∑ k, (f (tilt i (M k)) * g (M k) + f (M k) * g (tilt i (M k))) = 0)
    (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (k : κ) : ray n (M k) = 0 := by
  refine closed_noise_weight (∑ i, n i • tilt i) M (fun f => ?_) (ray n) (c := 2) two_ne_zero (ray_tilt n hn) k
  have e : ∀ k, f ((∑ i, n i • tilt i) (M k)) * f (M k) + f (M k) * f ((∑ i, n i • tilt i) (M k))
      = ∑ i, n i * (f (tilt i (M k)) * f (M k) + f (M k) * f (tilt i (M k))) := by
    intro k; simp [Fin.sum_univ_three, LinearMap.add_apply]; ring
  rw [sum_congr rfl fun k _ => e k, sum_comm]
  exact sum_eq_zero fun i _ => by rw [← mul_sum, h i f f, mul_zero]

/-- Noise in the energy, momentum and stress that is compatible with the agreement of two orders
of advance acts only through the trace `T₀₀ - T₁₁ - T₂₂ - T₃₃`. -/
theorem closed_stress_noise {κ : Type} [Fintype κ] (M : κ → Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ k a b, M k a b = M k b a)
    (h : ∀ i, ∀ f g : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ, ∑ k, (f (tilt i (M k)) * g (M k) + f (M k) * g (tilt i (M k))) = 0)
    (k : κ) : M k = M k 0 0 • Matrix.diagonal ![1, -1, -1, -1] := by
  have r := fun n hn => closed_noise_ray M h n hn k
  have ev : ∀ n : Fin 3 → ℝ, ray n (M k) = M k 0 0 + n 0 ^ 2 * M k 1 1 + n 1 ^ 2 * M k 2 2 + n 2 ^ 2 * M k 3 3
      + 2 * (n 0 * M k 0 1 + n 1 * M k 0 2 + n 2 * M k 0 3)
      + 2 * (n 0 * n 1 * M k 1 2 + n 0 * n 2 * M k 1 3 + n 1 * n 2 * M k 2 3) := by
    intro n
    simp [ray, lightlike, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hs k 1 0, hs k 2 0, hs k 3 0, hs k 2 1, hs k 3 1, hs k 3 2]
    ring
  have a1 := r ![1, 0, 0] (by simp); have a2 := r ![-1, 0, 0] (by simp)
  have b1 := r ![0, 1, 0] (by simp); have b2 := r ![0, -1, 0] (by simp)
  have c1 := r ![0, 0, 1] (by simp); have c2 := r ![0, 0, -1] (by simp)
  have d1 := r ![3/5, 4/5, 0] (by simp; norm_num); have d2 := r ![3/5, 0, 4/5] (by simp; norm_num)
  have d3 := r ![0, 3/5, 4/5] (by simp; norm_num)
  rw [ev] at a1 a2 b1 b2 c1 c2 d1 d2 d3
  simp at a1 a2 b1 b2 c1 c2 d1 d2 d3
  have s := hs k
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal] <;>
    linarith [s 1 0, s 2 0, s 3 0, s 2 1, s 3 1, s 3 2]

/-- The metric responds to combinations of the noise operators, hence at most to the trace. -/
theorem classical_metric_response {κ : Type} [Fintype κ] (M : κ → Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ k a b, M k a b = M k b a)
    (h : ∀ i, ∀ f g : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ, ∑ k, (f (tilt i (M k)) * g (M k) + f (M k) * g (tilt i (M k))) = 0)
    (a : κ → ℝ) : ∑ k, a k • M k = (∑ k, a k * M k 0 0) • Matrix.diagonal ![1, -1, -1, -1] := by
  rw [sum_smul]; exact sum_congr rfl fun k _ => by rw [mul_smul, ← closed_stress_noise M hs h k]

/-- A positive form with `z = D(p,K)`, `conj z = D(K,p)` and `z - conj z = [S,K]`. -/
theorem response_requires_noise {d e : ℝ} {z s : ℂ} (hcs : Complex.normSq z ≤ d * e) (hs : z - (starRingEnd ℂ) z = s) :
    Complex.normSq s / 4 ≤ d * e := by
  have : Complex.normSq s = 4 * z.im ^ 2 := by rw [← hs]; simp [Complex.normSq_apply]; ring
  have h2 : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply]; ring
  nlinarith [sq_nonneg z.re]

/-- The least heat in one direction, from the least product of the two diffusions. -/
theorem least_heat {m₁ m₂ w₁ w₂ b : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (h : b ^ 2 ≤ w₁ * w₂) :
    b / Real.sqrt (m₁ * m₂) ≤ w₁ / (2 * m₁) + w₂ / (2 * m₂) := by
  have hm : 0 < m₁ * m₂ := mul_pos h₁ h₂
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [div_pow, Real.sq_sqrt hm.le, div_le_iff₀ hm]
  have e : (w₁ / (2 * m₁) + w₂ / (2 * m₂)) ^ 2 * (m₁ * m₂) = w₁ * w₂ + (w₁ * m₂ - w₂ * m₁) ^ 2 / (4 * (m₁ * m₂)) := by
    field_simp; ring
  rw [e]; have : 0 ≤ (w₁ * m₂ - w₂ * m₁) ^ 2 / (4 * (m₁ * m₂)) := by positivity
  linarith

end NotClassical

/-! ### Quantum closure -/

/-- Lemma 13.3 in finite dimension: an identity between left and right multiplications survives their exchange. -/
theorem exchange {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] (a b : ι → Matrix n n ℂ)
    (h : ∀ x : Matrix n n ℂ, ∑ r, a r * x * b r = 0) (x : Matrix n n ℂ) : ∑ r, b r * x * a r = 0 := by
  have key : ∀ i k l j, ∑ r, a r i k * b r l j = 0 := by
    intro i k l j
    have := congrFun (congrFun (h (Matrix.single k l 1)) i) j
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.single, Finset.sum_ite_eq, ite_and] using this
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Matrix.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := key l j i k
  calc ∑ r, b r i k * x k l * a r l j = x k l * ∑ r, a r l j * b r i k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    _ = 0 := by rw [this, mul_zero]

/-- The step of Theorem 14.3 from order zero to all orders: if `d s + s d` is invertible, every closed element is exact. -/
theorem deformed_exact {A : Type*} [Ring A] (d s : A) (u : Aˣ) (hd : d * d = 0) (hu : d * s + s * d = u)
    (c : A) (hc : d * c = 0) : c = d * (↑u⁻¹ * s * c) := by
  have com : d * (u : A) = u * d := by
    rw [← hu, mul_add, add_mul, ← mul_assoc, hd, zero_mul, zero_add, mul_assoc s d d, hd, mul_zero, add_zero, mul_assoc]
  have com' : d * (↑u⁻¹ : A) = ↑u⁻¹ * d := by
    calc d * (↑u⁻¹ : A) = ↑u⁻¹ * (u * d) * ↑u⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * d := by rw [← com, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  have hc' : (u : A) * c = d * s * c := by rw [← hu, add_mul, mul_assoc s d c, hc, mul_zero, add_zero]
  calc c = ↑u⁻¹ * (u * c) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = d * (↑u⁻¹ * s * c) := by rw [hc', mul_assoc d s c, ← mul_assoc, ← com', mul_assoc, mul_assoc]

/-- Proposition 14.2: if every instant generates everything, evolution between instants exists,
does not depend on the process and preserves products. -/
theorem slice_evolution {I B : Type*} [Ring B] (S : I → Type*) [∀ i, Ring (S i)] (e : ∀ i, S i ≃+* B) :
    ∃ U : ∀ i j, S i ≃+* S j, (∀ i j a, e j (U i j a) = e i a) ∧ ∀ i j k a, U j k (U i j a) = U i k a :=
  ⟨fun i j => (e i).trans (e j).symm, by intros; simp, by intros; simp⟩

/-! ### Spacetime from observers (Section 7) -/

open scoped RealInnerProductSpace

/-- If `a v + b w = k (v + w)` for one pair of linearly independent vectors, then `a = k` and `b = k`. -/
theorem same_speed {V : Type*} [AddCommGroup V] [Module ℝ V] {v w : V} (h : LinearIndependent ℝ ![v, w]) {a b k : ℝ}
    (e : a • v + b • w = k • (v + w)) : a = k ∧ b = k := by
  have h0 : (a - k) • v + (b - k) • w = 0 := by
    have : (a - k) • v + (b - k) • w = (a • v + b • w) - k • (v + w) := by simp only [sub_smul, smul_add]; abel
    rw [this, e, sub_self]
  have := LinearIndependent.pair_iff.mp h _ _ h0
  exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩

/-- If `a(|v|) v + u` takes the same value at two independent vectors of equal length, then `a = 0` at that length. -/
theorem lengths_suffice {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : ℝ → ℝ) (u : V) {v w : V}
    (hvw : v ≠ w) (hn : ‖v‖ = ‖w‖) (e : a ‖v‖ • v + u = a ‖w‖ • w + u) : a ‖v‖ = 0 := by
  have h1 : a ‖v‖ • (v - w) = 0 := by
    have := add_right_cancel e
    rw [smul_sub, this, hn, sub_self]
  rcases smul_eq_zero.mp h1 with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hvw

/-- `Hy` is unchanged by a tilt. `Hey, Hyy, Hys` are second derivatives, `hQ` is the y-derivative of the clock equation,
`hom` is homogeneity of `Hy`. -/
theorem tilt_invariant {c2 e y s H He Hy Hey Hyy Hys : ℝ}
    (hQ : c2 * He * Hey + H * Hyy - 4 * y * Hy * Hyy - Hy ^ 2 = 0) (hom : e * Hey + 2 * y * Hyy + s * Hys = -Hy) :
    (c2 * He + e * Hy) * Hey + (H - 2 * y * Hy) * Hyy + s * Hy * Hys = 0 := by
  linear_combination hQ + Hy * hom

/-- Under a tilt `d` of the instant the slope changes by `d`, the shift by `gtt d` and the recorded metric by `N d + d N`.
The metric of events does not change to first order. -/
theorem metric_of_events (gtt Ni Nj ti tj di dj : ℝ) :
    (gtt * di - gtt * di = 0) ∧
    ((Ni * dj + Nj * di) - (di * Nj + ti * (gtt * dj)) - (dj * Ni + tj * (gtt * di)) + gtt * (di * tj + ti * dj) = 0) := by
  constructor <;> ring

/-- The clock equation says that the normal part of an advance has norm `-c^2 H_e^2`. -/
theorem signature {c2 y H He Hy : ℝ} : c2 * He ^ 2 + 2 * Hy * (H - 2 * y * Hy) = 0 ↔ 2 * H * Hy - 4 * y * Hy ^ 2 = -(c2 * He ^ 2) := by
  constructor <;> intro h <;> linarith

/-- Clocks whose energy does not depend on their spacing: `H = e f(z)`, `z = c^2 y / e^2`. The clock equation leaves
only `f^2 = f(0)^2 (1 - z)`, that is `H^2 = f(0)^2 (e^2 - c^2 y)`. -/
theorem energy_of_motion (f f' : ℝ → ℝ) (hf : ∀ z ∈ Set.Ico (0:ℝ) 1, HasDerivAt f (f' z) z)
    (he : ∀ z ∈ Set.Ico (0:ℝ) 1, f z - 2 * z * f' z ≠ 0)
    (hQ : ∀ z ∈ Set.Ico (0:ℝ) 1, (f z - 2 * z * f' z) ^ 2 + 2 * f' z * (f z - 2 * z * f' z) = 0) :
    ∀ z ∈ Set.Ico (0:ℝ) 1, f z ^ 2 = f 0 ^ 2 * (1 - z) := by
  have ode : ∀ z ∈ Set.Ico (0:ℝ) 1, f z + 2 * (1 - z) * f' z = 0 := by
    intro z hz
    have h1 : (f z - 2 * z * f' z) * (f z + 2 * (1 - z) * f' z) = 0 := by linear_combination hQ z hz
    exact (mul_eq_zero.mp h1).resolve_left (he z hz)
  have hg : ∀ z ∈ Set.Ico (0:ℝ) 1, HasDerivAt (fun z => f z ^ 2 / (1 - z)) 0 z := by
    intro z hz
    have hne : (1 - z) ≠ 0 := by have := hz.2; linarith
    have h1 : HasDerivAt (fun z => f z ^ 2) (2 * f z * f' z) z := by
      have h := (hf z hz).mul (hf z hz)
      have e1 : (fun z => f z ^ 2) = f * f := by ext x; simp [pow_two]
      rw [e1]; convert h using 1; ring
    have h2 : HasDerivAt (fun z : ℝ => 1 - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
    have h3 := h1.div h2 hne
    have h4 : (2 * f z * f' z * (1 - z) - f z ^ 2 * (-1)) / (1 - z) ^ 2 = 0 := by
      have : 2 * f z * f' z * (1 - z) - f z ^ 2 * (-1) = f z * (f z + 2 * (1 - z) * f' z) := by ring
      rw [this, ode z hz, mul_zero, zero_div]
    rwa [h4] at h3
  intro z hz
  have h0 : (0:ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨le_refl _, one_pos⟩
  have hc : f z ^ 2 / (1 - z) = f 0 ^ 2 / (1 - 0) := by
    refine (convex_Ico (0:ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun z => f z ^ 2 / (1 - z)) ?_ ?_ hz h0
    · exact fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      have hu : UniqueDiffWithinAt ℝ (Set.Ico (0:ℝ) 1) x := uniqueDiffOn_Ico 0 1 x hx
      rw [(hg x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin hu]
      ext; simp
  have hne : (1 - z) ≠ 0 := by have := hz.2; linarith
  rw [sub_zero, div_one, div_eq_iff hne] at hc
  exact hc

/-- With pressure `P = -Hs/He` and `(rho + P) gamma^2 = He/(2 s Hy)`, the energy density of a perfect fluid,
`(rho + P) gamma^2 - P`, equals `-e/s` exactly when the clock equation holds (c = 1). -/
theorem perfect_fluid {e y s H He Hy Hs : ℝ} (hs : s ≠ 0) (h1 : He ≠ 0) (h2 : Hy ≠ 0) (hom : e * He + 2 * y * Hy + s * Hs = H) :
    He / (2 * s * Hy) - (-Hs / He) = -e / s ↔ He ^ 2 + 2 * Hy * (H - 2 * y * Hy) = 0 := by
  have key : H - 2 * y * Hy = e * He + s * Hs := by linarith
  rw [key]; field_simp
  constructor <;> intro h <;> linarith

/-- Proposition 7.5(a): without a speed, a clock at rest (`y = 0`) has no weight. -/
theorem rest_weight_needs_speed {y H He Hy : ℝ} (hy : Hy ≠ 0) (hQ : (0:ℝ) * He ^ 2 + 2 * Hy * (H - 2 * y * Hy) = 0) (h0 : y = 0) : H = 0 := by
  subst h0
  have : 2 * Hy * H = 0 := by linear_combination hQ
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (by linarith : Hy = 0) hy
  · exact h

/-- The last step of Proposition 7.5(b): exponential growth in the wave number is not bounded by finitely many derivatives. -/
theorem no_smooth_evolution {r C D : ℝ} (hr : 0 < r) (hC : 0 < C) (m : ℕ) : ¬ ∀ k : ℕ, C * Real.exp (r * k) ≤ D * (1 + (k:ℝ)) ^ m := by
  intro h
  have h1 : Filter.Tendsto (fun k : ℕ => D * ((1 + (k:ℝ)) ^ m * Real.exp (-(r * (1 + (k:ℝ)))))) Filter.atTop (nhds (D * 0)) := by
    refine Filter.Tendsto.const_mul D ?_
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
    have h3 : Filter.Tendsto (fun k : ℕ => r * (1 + (k:ℝ))) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hr (Filter.tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)
    have h4 := (h2.comp h3).const_mul ((r ^ m)⁻¹)
    rw [mul_zero] at h4
    refine h4.congr fun k => ?_
    have hrm : r ^ m ≠ 0 := pow_ne_zero _ hr.ne'
    simp only [Function.comp, mul_pow]
    field_simp
  rw [mul_zero] at h1
  have h5 : ∀ k : ℕ, C * Real.exp (-r) ≤ D * ((1 + (k:ℝ)) ^ m * Real.exp (-(r * (1 + (k:ℝ))))) := by
    intro k
    have hk := mul_le_mul_of_nonneg_right (h k) (Real.exp_pos (-(r * (1 + (k:ℝ))))).le
    have e1 : C * Real.exp (r * k) * Real.exp (-(r * (1 + (k:ℝ)))) = C * Real.exp (-r) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e1] at hk
    calc C * Real.exp (-r) ≤ D * (1 + (k:ℝ)) ^ m * Real.exp (-(r * (1 + (k:ℝ)))) := hk
      _ = _ := by ring
  have h6 : C * Real.exp (-r) ≤ 0 := ge_of_tendsto' h1 h5
  have h7 : 0 < C * Real.exp (-r) := mul_pos hC (Real.exp_pos _)
  linarith

/-! ### Added in version 8 -/

section V8
open Finset

/-- With `P² = (x₁+x₂)² + Y²` and `Q² = (x₁-x₂)² + Y²` the condition `P + Q ≤ 2` is an ellipse. -/
theorem region_ellipse (x₁ x₂ Y : ℝ) :
    Real.sqrt ((x₁ + x₂) ^ 2 + Y ^ 2) + Real.sqrt ((x₁ - x₂) ^ 2 + Y ^ 2) ≤ 2 ↔
      x₁ ^ 2 ≤ 1 ∧ x₂ ^ 2 ≤ 1 ∧ Y ^ 2 ≤ (1 - x₁ ^ 2) * (1 - x₂ ^ 2) := by
  set P := Real.sqrt ((x₁ + x₂) ^ 2 + Y ^ 2) with hP
  set Q := Real.sqrt ((x₁ - x₂) ^ 2 + Y ^ 2) with hQ
  have p0 : 0 ≤ P := Real.sqrt_nonneg _
  have q0 : 0 ≤ Q := Real.sqrt_nonneg _
  have p2 : P ^ 2 = (x₁ + x₂) ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have q2 : Q ^ 2 = (x₁ - x₂) ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have pq : 0 ≤ P * Q := mul_nonneg p0 q0
  have pq2 : (P * Q) ^ 2 = (x₁ ^ 2 + x₂ ^ 2 + Y ^ 2) ^ 2 - 4 * x₁ ^ 2 * x₂ ^ 2 := by rw [mul_pow, p2, q2]; ring
  constructor
  · intro h
    have h1 : P * Q ≤ 2 - (x₁ ^ 2 + x₂ ^ 2 + Y ^ 2) := by nlinarith
    have h2 : (P * Q) ^ 2 ≤ (2 - (x₁ ^ 2 + x₂ ^ 2 + Y ^ 2)) ^ 2 := pow_le_pow_left₀ pq h1 2
    have h3 : Y ^ 2 ≤ (1 - x₁ ^ 2) * (1 - x₂ ^ 2) := by nlinarith
    have h4 : 0 ≤ (1 - x₁ ^ 2) * (1 - x₂ ^ 2) := le_trans (sq_nonneg Y) h3
    have h5 : x₁ ^ 2 + x₂ ^ 2 ≤ 2 := by nlinarith [sq_nonneg Y]
    refine ⟨?_, ?_, h3⟩
    · by_contra hn; push Not at hn; nlinarith
    · by_contra hn; push Not at hn; nlinarith
  · rintro ⟨h1, h2, h3⟩
    have h4 : x₁ ^ 2 + x₂ ^ 2 + Y ^ 2 ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg x₁, sq_nonneg x₂]
    have h5 : P * Q ≤ 2 - (x₁ ^ 2 + x₂ ^ 2 + Y ^ 2) := abs_le_of_sq_le_sq' (by rw [pq2]; nlinarith) (by linarith) |>.2
    nlinarith [sq_nonneg (P + Q)]

/-- One system is measured weakly, one bit is sent, the other system gets a phase: the two coherences. -/
theorem one_bit (t g : ℝ) (ht : |t| ≤ 1) :
    2 * (Real.sqrt ((1 + t) / 2) * Real.sqrt ((1 - t) / 2)) = Real.sqrt (1 - t ^ 2) ∧
    ((1 + t) / 2 : ℂ) * Complex.exp (g * Complex.I) + ((1 - t) / 2 : ℂ) * Complex.exp (-(g * Complex.I))
      = Real.cos g + (t * Real.sin g) * Complex.I := by
  rw [abs_le] at ht
  constructor
  · rw [← Real.sqrt_mul (by linarith), show (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 2 ^ 2 by ring, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by norm_num)]
    ring
  · rw [show -(↑g * Complex.I) = ((-g : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring

/-- A random choice between the two directions of the message, and between two signs, reaches every pair of
imaginary parts with `|y₁| + |y₂| ≤ S`. -/
theorem all_reached {S y₁ y₂ : ℝ} (hS : 0 < S) (h : |y₁| + |y₂| ≤ S) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 ∧ (a - b) * S = y₁ ∧ (c - d) * S = y₂ := by
  have h1 : |y₁| / S + |y₂| / S ≤ 1 := by rw [← add_div, div_le_one hS]; exact h
  have e : ∀ y : ℝ, |y| = max y 0 + max (-y) 0 ∧ y = max y 0 - max (-y) 0 := by
    intro y; rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, max_eq_left hy, max_eq_right (by linarith)]; constructor <;> ring
    · rw [abs_of_nonpos hy, max_eq_right hy, max_eq_left (by linarith)]; constructor <;> ring
  set r := (1 - |y₁| / S - |y₂| / S) / 4 with hr
  have r0 : 0 ≤ r := by rw [hr]; apply div_nonneg <;> linarith
  refine ⟨max y₁ 0 / S + r, max (-y₁) 0 / S + r, max y₂ 0 / S + r, max (-y₂) 0 / S + r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (div_nonneg (le_max_right _ _) hS.le) r0
  · exact add_nonneg (div_nonneg (le_max_right _ _) hS.le) r0
  · exact add_nonneg (div_nonneg (le_max_right _ _) hS.le) r0
  · exact add_nonneg (div_nonneg (le_max_right _ _) hS.le) r0
  · have a1 := (e y₁).1; have a2 := (e y₂).1
    have b1 : max y₁ 0 / S + max (-y₁) 0 / S = |y₁| / S := by rw [a1, add_div]
    have b2 : max y₂ 0 / S + max (-y₂) 0 / S = |y₂| / S := by rw [a2, add_div]
    rw [hr]; linarith
  · have := (e y₁).2; field_simp; linarith
  · have := (e y₂).2; field_simp; linarith

/-- The clocks' lapse under a tilt: `X H_e = -2 H_e H_y j` follows from the `e`-derivative of the clock equation. -/
theorem tilt_of_lapse {c2 e y s H He Hy Hee Hey Hes : ℝ}
    (hQ : 2 * c2 * He * Hee + 2 * Hey * (H - 2 * y * Hy) + 2 * Hy * (He - 2 * y * Hey) = 0)
    (hom : e * Hee + 2 * y * Hey + s * Hes = 0) :
    2 * (c2 * He + e * Hy) * Hee + 2 * (H - 2 * y * Hy) * Hey + 2 * s * Hy * Hes = -2 * He * Hy := by
  linear_combination hQ + 2 * Hy * hom

/-- Displacement of the noise and change of the lapse cancel in the difference between two orders. `dn, dm` are the
derivatives of the two advances, `dHe` that of the lapse along the instant, `X = -2 He Hy j` its change under a tilt. -/
theorem weighted_clocks {n m dn dm He dHe Hy j X : ℝ} (hX : X = -2 * He * Hy * j) :
    -(2 * n * Hy * j) * (dm * He + m * dHe) + (2 * m * Hy * j) * (dn * He + n * dHe) + m * (X * dn) - n * (X * dm) = 0 := by
  subst hX; ring

/-- Change of variables from density and `γ²` of the clocks to energy and momentum: `r = ρ'`, `σ = c_s²`, `W = ν ρ'`,
`W' = r (1 + σ)`, `P' = σ r`. The determinant vanishes only where the clocks move at `1/c_s`. -/
theorem sound_fold {ν r σ g : ℝ} (hg : 1 ≤ g) (hν : 0 < ν) (hr : 0 < r) :
    ((r * (1 + σ)) * g - σ * r) * ((ν * r) ^ 2 * (2 * g - 1)) - (ν * r) * (2 * (ν * r) * (r * (1 + σ)) * g * (g - 1))
      = (ν * r) ^ 2 * r * g * (1 - σ * (1 - 1 / g)) ∧
    ((ν * r) ^ 2 * r * g * (1 - σ * (1 - 1 / g)) = 0 ↔ σ * (1 - 1 / g) = 1) := by
  have g0 : g ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · have h : (ν * r) ^ 2 * r * g ≠ 0 := by positivity
    rw [mul_eq_zero, or_iff_right h]; constructor <;> intro h <;> linarith

open MeasureTheory in
/-- A finite distribution of `P₊ ≥ 0` whose mean of `P₊/(ε+P₊)` does not change under a boost sits at zero. -/
theorem no_frame_independent_rate {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) (hp : ∀ᵐ p ∂μ, 0 ≤ p)
    (h : ∫ p, ε * p / (ε + p) ^ 2 ∂μ = 0) : ∀ᵐ p ∂μ, p = 0 := by
  have hn : 0 ≤ᵐ[μ] fun p => ε * p / (ε + p) ^ 2 := by filter_upwards [hp] with p h0; positivity
  have hm : Measurable fun p : ℝ => ε * p / (ε + p) ^ 2 := by fun_prop
  have hi : Integrable (fun p => ε * p / (ε + p) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (1:ℝ)) hm.aestronglyMeasurable ?_
    filter_upwards [hp] with p h0
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith [mul_nonneg hε.le h0, sq_nonneg p, sq_nonneg ε]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).1 h, hp] with p h1 h0
  have h2 : ε * p / (ε + p) ^ 2 = 0 := h1
  have h3 : (ε + p) ^ 2 ≠ 0 := by positivity
  rcases (div_eq_zero_iff.1 h2) with h4 | h4
  · rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 hε.ne'
    · exact h5
  · exact absurd h4 h3

/-- Rate of a boost and distance to the multiples of the metric on the three parts of a symmetric tensor. -/
theorem boost_response (a : ℝ) (v : Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : ∀ i j, S i j = S j i) :
    (∑ i : Fin 3, (4 * v i ^ 2 + 2 * ∑ j, (S i j + a * (if i = j then 1 else 0)) ^ 2
        + ∑ j, ∑ k, ((if i = j then 1 else 0) * v k + (if i = k then 1 else 0) * v j) ^ 2))
      = 6 * (2 * ∑ i, v i ^ 2) + 2 * (∑ i, ∑ j, (S i j - (∑ k, S k k) / 3 * (if i = j then 1 else 0)) ^ 2)
        + 8 * (3 / 4 * (a + (∑ k, S k k) / 3) ^ 2) := by
  simp only [Fin.sum_univ_three]
  simp
  rw [hS 1 0, hS 2 0, hS 2 1]
  ring

/-- Several fields: if `Σ π_A (M v)_A = c² Σ π_A v_A` for all momenta and gradients, the matrix `M` is `c²`. -/
theorem same_speed_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (c2 : ℝ)
    (h : ∀ p v : ι → ℝ, p ⬝ᵥ (M.mulVec v) = c2 * (p ⬝ᵥ v)) : M = c2 • (1 : Matrix ι ι ℝ) := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

end V8

section V9

/-- Corollary 14.7(a): the gradient term of a matter wave `√n e^{-imt} z` with `|z| = 1`. All terms carry a common factor `1/m`. Here `p` stands for `∂n / 2√n`, `q` for `m √n ∂t`, `w` for `√n ∂z`, and `Im ⟪z, w⟫` for `√n β`. -/
theorem matter_wave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z w : E) (hz : ‖z‖ = 1)
    (hw : (inner ℂ z w).re = 0) (p q : ℝ) :
    ‖((p : ℂ) - (q : ℂ) * Complex.I) • z + w‖ ^ 2 = p ^ 2 + (q - (inner ℂ z w).im) ^ 2 + (‖w‖ ^ 2 - (inner ℂ z w).im ^ 2) := by
  have h := @norm_add_sq ℂ E _ _ _ (((p : ℂ) - (q : ℂ) * Complex.I) • z) w
  rw [h, norm_smul, hz, inner_smul_left]
  have h1 : ‖((p : ℂ) - (q : ℂ) * Complex.I)‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 : RCLike.re ((starRingEnd ℂ) ((p : ℂ) - (q : ℂ) * Complex.I) * inner ℂ z w) = -(q * (inner ℂ z w).im) := by
    simp [Complex.mul_re, hw]
  rw [h2, mul_one, h1]; ring

/-- Corollary 14.7(b): the potential `v = ρ - νρ'/2` at `n = ν / 2ρ'` returns density of clocks, energy density and pressure. -/
theorem clock_potential {ν ρ r : ℝ} (hr : r ≠ 0) :
    2 * (ν / (2 * r)) * r = ν ∧ ν / (2 * r) * r ^ 2 + (ρ - ν * r / 2) = ρ ∧ ν / (2 * r) * r ^ 2 - (ρ - ν * r / 2) = ν * r - ρ := by
  refine ⟨by field_simp, ?_, ?_⟩ <;> field_simp <;> ring

/-- Corollary 14.7(b): with `v' = ρ'^2` and `v'' = 4ρ'^3 s / ν(1-s)` the field has sound of squared speed `s`, and `v` is convex for `0 ≤ s < 1`. -/
theorem clock_sound {ν r s : ℝ} (hν : 0 < ν) (hr : 0 < r) (h0 : 0 ≤ s) (h1 : s < 1) :
    let n := ν / (2 * r); let v2 := 4 * r ^ 3 * s / (ν * (1 - s)); 0 ≤ v2 ∧ n * v2 / (2 * r ^ 2 + n * v2) = s := by
  have h : 0 < 1 - s := by linarith
  refine ⟨by positivity, ?_⟩
  have e : ν / (2 * r) * (4 * r ^ 3 * s / (ν * (1 - s))) = 2 * r ^ 2 * s / (1 - s) := by field_simp; ring
  simp only [e]
  have : 2 * r ^ 2 + 2 * r ^ 2 * s / (1 - s) = 2 * r ^ 2 / (1 - s) := by field_simp; ring
  rw [this]; field_simp

/-- A convex potential gives sound that is real and slower than light. -/
theorem convex_sound {n v1 v2 : ℝ} (hn : 0 < n) (h1 : 0 < v1) (h2 : 0 ≤ v2) :
    0 ≤ n * v2 / (2 * v1 + n * v2) ∧ n * v2 / (2 * v1 + n * v2) < 1 := by
  have h : 0 ≤ n * v2 := by positivity
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

/-- A concave potential, as sound faster than light would need, has a growing wave: one root `y = ω²` of the dispersion relation is negative for long waves. -/
theorem concave_grows {n v1 v2 k2 : ℝ} (hk : 0 < k2) (h : k2 + 2 * n * v2 < 0) :
    ∃ y < 0, (y - k2 - 2 * n * v2) * (y - k2) = 4 * v1 * y := by
  set b := k2 + n * v2 + 2 * v1 with hb
  set c := k2 * (k2 + 2 * n * v2) with hc
  have hc0 : c < 0 := mul_neg_of_pos_of_neg hk h
  have hd : 0 ≤ b ^ 2 - c := by nlinarith [sq_nonneg b]
  have hs := Real.sq_sqrt hd
  refine ⟨b - Real.sqrt (b ^ 2 - c), ?_, ?_⟩
  · have : |b| < Real.sqrt (b ^ 2 - c) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
    linarith [le_abs_self b]
  · have : (b - Real.sqrt (b ^ 2 - c)) ^ 2 - 2 * b * (b - Real.sqrt (b ^ 2 - c)) + c = 0 := by ring_nf; ring_nf at hs; linarith
    rw [hb, hc] at *; nlinarith [this]

end V9

section V11
open Finset

/-- Two commuting tilts act on the covector `N` as one number times the identity (Proposition 6.4). `T l i` is the change of `N i` under a tilt in direction `l`. -/
theorem tilt_is_a_number (T : Fin 3 → Fin 3 → ℝ)
    (h : ∀ k l i j : Fin 3, T l i * (if k = j then 1 else 0) + T l j * (if k = i then 1 else 0)
      = T k i * (if l = j then 1 else 0) + T k j * (if l = i then 1 else 0)) :
    ∀ l i, T l i = if l = i then T 0 0 else 0 := by
  have h1 := h 1 0 1 1; have h2 := h 2 0 2 2; have h3 := h 0 1 0 0; have h4 := h 2 1 2 2; have h5 := h 0 2 0 0; have h6 := h 1 2 1 1
  have h7 := h 1 0 0 1; have h8 := h 2 0 0 2
  intro l i
  fin_cases l <;> fin_cases i <;> simp at * <;> linarith

/-- A vector `w` for which `(w·a) b - (w·b) a` is always a multiple of one covector `j` vanishes (Theorem 7.1, lengths alone decide). For `j = 0` this is the last step of Proposition 6.4. -/
theorem no_hidden_order (w j : Fin 3 → ℝ)
    (h : ∀ a b : Fin 3 → ℝ, ∃ c : ℝ, ∀ i, (∑ k, w k * a k) * b i - (∑ k, w k * b k) * a i = c * j i) : w = 0 := by
  by_contra hw
  obtain ⟨p, hp⟩ : ∃ p, w p ≠ 0 := by
    by_contra hh; exact hw (funext fun i => by_contra fun hi => hh ⟨i, hi⟩)
  -- the covectors annihilated by w fill a plane, which no single direction j contains
  have key : ∀ b : Fin 3 → ℝ, (∑ k, w k * b k) = 0 → ∃ c : ℝ, ∀ i, b i = c * j i := by
    intro b hb
    obtain ⟨c, hc⟩ := h (fun k => if k = p then (w p)⁻¹ else 0) b
    refine ⟨c, fun i => ?_⟩
    have := hc i
    rw [hb] at this
    simpa [hp] using this
  have k1 := key ![w 1, -w 0, 0] (by simp [Fin.sum_univ_three]; ring)
  have k2 := key ![w 2, 0, -w 0] (by simp [Fin.sum_univ_three]; ring)
  have k3 := key ![0, w 2, -w 1] (by simp [Fin.sum_univ_three]; ring)
  obtain ⟨c1, h1⟩ := k1; obtain ⟨c2, h2⟩ := k2; obtain ⟨c3, h3⟩ := k3
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2
  have d0 := h3 0; have d1 := h3 1; have d2 := h3 2
  simp at a0 a1 a2 b0 b1 b2 d0 d1 d2
  have e0 : w 0 = 0 := by
    have : w 0 * w 0 = 0 := by
      have : w 0 * w 0 = (c1 * j 1) * (c2 * j 2) := by rw [← a1, ← b2]; ring
      rw [this]; rcases a2 with h | h <;> simp [h]
    simpa using this
  have e1 : w 1 = 0 := by
    have : w 1 * w 1 = 0 := by
      have : w 1 * w 1 = -((c1 * j 0) * (c3 * j 2)) := by rw [← a0, ← d2]; ring
      rw [this]; rcases a2 with h | h <;> simp [h]
    simpa using this
  have e2 : w 2 = 0 := by
    have : w 2 * w 2 = 0 := by
      have : w 2 * w 2 = (c2 * j 0) * (c3 * j 1) := by rw [← b0, ← d1]
      rw [this]; rcases b1 with h | h <;> simp [h]
    simpa using this
  fin_cases p <;> simp_all

/-- The form through which the curvature enters second derivatives of the metric vanishes on two equal squares `k ⊗ k` (Theorem 6.5, step 1). -/
noncomputable def curvForm (Φ x y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(1/2) * ((Φ * x).trace * y.trace + (Φ * y).trace * x.trace - (Φ * x * y).trace - (Φ * y * x).trace)

theorem curvForm_square (Φ : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) :
    curvForm Φ (Matrix.vecMulVec k k) (Matrix.vecMulVec k k) = 0 := by
  simp [curvForm, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three]; ring

/-- On symmetric tensors `curvForm Φ` determines `Φ` (Theorem 6.5, step 1). -/
theorem curvForm_injective (Φ : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, Φ i j = Φ j i)
    (h : ∀ x y : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, x i j = x j i) → (∀ i j, y i j = y j i) → curvForm Φ x y = 0) : Φ = 0 := by
  let S : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun a b => Matrix.single a b (1:ℝ) + Matrix.single b a (1:ℝ)
  have E : ∀ a b i j : Fin 3, S a b i j = S a b j i := by
    intro a b i j
    simp only [S, Matrix.add_apply, Matrix.single_apply]
    rw [add_comm]
    congr 1 <;> simp only [and_comm]
  have H := fun a b c d : Fin 3 => h _ _ (E a b) (E c d)
  have h01 := H 0 0 1 1; have h02 := H 0 0 2 2; have h12 := H 1 1 2 2
  have g01 := H 0 1 2 2; have g02 := H 0 2 1 1; have g12 := H 1 2 0 0
  simp [S, curvForm, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three] at h01 h02 h12 g01 g02 g12
  have s1 := hs 0 1; have s2 := hs 0 2; have s3 := hs 1 2
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Three dimensions: a symmetric form in four arguments that vanishes when two of them are the same square vanishes on every combination of three squares (Theorem 6.5, step 1). -/
theorem three_squares {W : Type*} [AddCommGroup W] [Module ℝ W] (U : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (s12 : ∀ a b c d, U a b c d = U b a c d) (s23 : ∀ a b c d, U a b c d = U a c b d) (s34 : ∀ a b c d, U a b c d = U a b d c)
    (k : Fin 3 → W) (h : ∀ i y z, U (k i) (k i) y z = 0) (x : Fin 3 → ℝ) :
    U (∑ i, x i • k i) (∑ i, x i • k i) (∑ i, x i • k i) (∑ i, x i • k i) = 0 := by
  have t : ∀ a b c d : Fin 3, U (k a) (k b) (k c) (k d) = 0 := by
    have p13 : ∀ (a : Fin 3) (y z : W), U (k a) y (k a) z = 0 := fun a y z => by rw [s23]; exact h a y z
    have p14 : ∀ (a : Fin 3) (y z : W), U (k a) y z (k a) = 0 := fun a y z => by rw [s34]; exact p13 a y z
    have p23 : ∀ (a : Fin 3) (y z : W), U y (k a) (k a) z = 0 := fun a y z => by rw [s12]; exact p13 a y z
    have p24 : ∀ (a : Fin 3) (y z : W), U y (k a) z (k a) = 0 := fun a y z => by rw [s12]; exact p14 a y z
    have p34 : ∀ (a : Fin 3) (y z : W), U y z (k a) (k a) = 0 := fun a y z => by rw [s23]; exact p24 a y z
    intro a b c d
    have : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
      revert a b c d; decide
    rcases this with e | e | e | e | e | e <;> subst e
    · exact h _ _ _
    · exact p13 _ _ _
    · exact p14 _ _ _
    · exact p23 _ _ _
    · exact p24 _ _ _
    · exact p34 _ _ _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, t, mul_zero, Finset.sum_const_zero]

/-- A symmetric form in four arguments that vanishes on the diagonal vanishes (polarization, Theorem 6.5, step 1). -/
theorem four_form_polarization {W : Type*} [AddCommGroup W] [Module ℝ W] (U : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (s12 : ∀ a b c d, U a b c d = U b a c d) (s23 : ∀ a b c d, U a b c d = U a c b d) (s34 : ∀ a b c d, U a b c d = U a b d c)
    (h : ∀ x, U x x x x = 0) (a b : W) : U a a b b = 0 ∧ U a a a b = 0 := by
  have e : ∀ t : ℝ, 4 * t * U a a a b + 6 * t ^ 2 * U a a b b + 4 * t ^ 3 * U a b b b = 0 := by
    intro t
    have := h (a + t • b)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    have r1 : U a a b a = U a a a b := s34 _ _ _ _
    have r2 : U a b a a = U a a a b := by rw [s23]; exact r1
    have r3 : U b a a a = U a a a b := by rw [s12]; exact r2
    have r4 : U a b a b = U a a b b := s23 _ _ _ _
    have r5 : U b a a b = U a a b b := by rw [s12]; exact r4
    have r6 : U a b b a = U a a b b := by rw [s34]; exact r4
    have r7 : U b a b a = U a a b b := by rw [s12]; exact r6
    have r8 : U b b a a = U a a b b := by rw [s23]; exact r7
    have r9 : U b a b b = U a b b b := s12 _ _ _ _
    have r10 : U b b a b = U a b b b := by rw [s23]; exact r9
    have r11 : U b b b a = U a b b b := by rw [s34]; exact r10
    have ha := h a; have hb := h b
    rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, ha, hb] at this
    linarith
  have e1 := e 1; have e2 := e (-1); have e3 := e 2
  constructor <;> linarith

/-- Einstein's energy density from the quadratic Lagrangian (Theorem 6.5, step 2): with `p = (α/2c²)(v - tr v)` one has `p·v - (α/4c²)(v·v - (tr v)²) = (c²/α)(p·p - ½ (tr p)²)`. -/
theorem einstein_kinetic (α c2 : ℝ) (hα : α ≠ 0) (hc : c2 ≠ 0) (v : Matrix (Fin 3) (Fin 3) ℝ) :
    let p : Matrix (Fin 3) (Fin 3) ℝ := (α / (2 * c2)) • (v - v.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (∑ i, ∑ j, p i j * v i j) - α / (4 * c2) * ((∑ i, ∑ j, v i j ^ 2) - v.trace ^ 2)
      = c2 / α * ((∑ i, ∑ j, p i j ^ 2) - 1 / 2 * p.trace ^ 2) := by
  simp [Matrix.trace, Fin.sum_univ_three]
  field_simp
  ring

/-- A coefficient that multiplies a change of the momentum density, while everything else stays fixed, is a constant (Theorem 7.1, (a) implies (c)). -/
theorem one_constant {V : Type*} [AddCommGroup V] [Module ℝ V] (γ : ℝ → ℝ) (A B d : V) (hd : d ≠ 0)
    (h : ∀ e, (2 * γ e) • d = A - B) (e e' : ℝ) : γ e = γ e' := by
  have h1 : (2 * γ e) • d = (2 * γ e') • d := by rw [h e, h e']
  have := smul_left_injective ℝ hd h1
  linarith

/-- The time-time component at rest is rest energy over inertia: for `H = e h(y/e²)` the squared speed of (7.2) is `E₀/m`, with `1/2m = dE/dy` at fixed weight and `E₀ = -e` (Section 7.1). -/
theorem rest_energy_over_inertia {e H He Hy c2 : ℝ} (hH : H = e * He) (h0 : He ≠ 0) (hQ : c2 * He ^ 2 + 2 * Hy * H = 0) :
    c2 = (-e) * (2 * (Hy / He)) := by
  subst hH
  have : He * (c2 * He + 2 * Hy * e) = 0 := by linarith
  have h1 : c2 * He + 2 * Hy * e = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h0
    · exact h
  field_simp
  linarith

/-- Pressure and `ρ + P` of the clocks are the same on all instants through an event (Theorem 7.2): under a tilt `X H = 0`, `X H_y = 0`, `X H_e = -2 H_e H_y`, `X s = 2 s H_y`, `X (s H_s) = 0`. -/
theorem fluid_is_scalar {s He Hy Hs XHe XHs Xs : ℝ} (hs : s ≠ 0) (h1 : XHe = -2 * He * Hy) (h2 : Xs = 2 * s * Hy) (h3 : Xs * Hs + s * XHs = 0) :
    XHs * He - Hs * XHe = 0 ∧ Xs * He + s * XHe = 0 := by
  subst h1; subst h2
  have : XHs = -2 * Hy * Hs := by
    have : s * (XHs + 2 * Hy * Hs) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs
    · linarith
  subst this
  constructor <;> ring
end V11

section V12
open Finset

/-- A symmetric matrix whose quadratic form vanishes is zero. -/
theorem quadratic_form_zero (t : Fin 3 → Fin 3 → ℝ) (hs : ∀ k l, t k l = t l k)
    (h : ∀ x : Fin 3 → ℝ, ∑ k, ∑ l, x k * x l * t k l = 0) : ∀ k l, t k l = 0 := by
  have a := h ![1,0,0]; have b := h ![0,1,0]; have c := h ![0,0,1]
  have d := h ![1,1,0]; have e := h ![1,0,1]; have f := h ![0,1,1]
  simp [Fin.sum_univ_three] at a b c d e f
  have s1 := hs 0 1; have s2 := hs 0 2; have s3 := hs 1 2
  intro k l; fin_cases k <;> fin_cases l <;> simp <;> linarith

/-- Closure with `c² ≠ 0` leaves no constraint among the rates (Lemma A.3). `z C` are the gradients of the constraints, `ρ B A` the matrices of second-order coefficients. -/
theorem no_constraint_on_rates {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ι → ι → ℝ) (z : ι → Fin 3 → Fin 3 → ℝ)
    (v : Fin 3 → Fin 3 → ℝ) (κ : ℝ) (hσ : ∀ B A C, σ B A C = σ B C A) (hz : ∀ C k l, z C k l = z C l k)
    (hn : ∀ x : Fin 3 → ℝ, IsNilpotent (Matrix.of fun B A => ∑ k, ∑ l, x k * x l * ∑ C, σ B A C * z C k l))
    (hv : ∀ B C, ∑ A, σ B A C * (∑ k, ∑ l, z A k l * v k l) = if B = C then κ else 0) :
    κ * Fintype.card ι = 0 := by
  have ht : ∀ k l, ∑ B, ∑ C, σ B B C * z C k l = 0 := by
    apply quadratic_form_zero
    · intro k l; simp only [hz _ k l]
    · intro x
      have := (Matrix.isNilpotent_trace_of_isNilpotent (hn x)).eq_zero
      rw [Matrix.trace] at this
      simp only [Matrix.diag_apply, Matrix.of_apply] at this
      rw [← this]
      simp only [Finset.mul_sum, Fin.sum_univ_three, Finset.sum_add_distrib]
  have h1 : ∑ B, ∑ A, σ B A B * (∑ k, ∑ l, z A k l * v k l) = κ * Fintype.card ι := by
    rw [Finset.sum_congr rfl (fun B _ => hv B B)]; simp [mul_comm]
  have h2 : ∑ B, ∑ A, σ B A B * (∑ k, ∑ l, z A k l * v k l) = ∑ k, ∑ l, v k l * ∑ B, ∑ C, σ B B C * z C k l := by
    simp only [Finset.mul_sum, Fin.sum_univ_three, hσ _ _ _]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
    rw [hσ B B A]; ring
  rw [← h1, h2]; simp [ht]
end V12
end ConditionalRealism

#print axioms ConditionalRealism.closed_iff
#print axioms ConditionalRealism.autonomy_not_enough
#print axioms ConditionalRealism.agreement_not_enough
#print axioms ConditionalRealism.core_invariant
#print axioms ConditionalRealism.core_agreement
#print axioms ConditionalRealism.core_autonomy
#print axioms ConditionalRealism.core_universal
#print axioms ConditionalRealism.boost_defect_sq
#print axioms ConditionalRealism.boost_decoder
#print axioms ConditionalRealism.einstein_from_neighbours
#print axioms ConditionalRealism.clock_core_invariant
#print axioms ConditionalRealism.clock_core_commutes
#print axioms ConditionalRealism.disk_response
#print axioms ConditionalRealism.one_quantum
#print axioms ConditionalRealism.energy_bounded
#print axioms ConditionalRealism.kinetic_selection
#print axioms ConditionalRealism.clock_core_largest
#print axioms ConditionalRealism.no_state_with_cnumber
#print axioms ConditionalRealism.metric_from_information
#print axioms ConditionalRealism.energy_composition
#print axioms ConditionalRealism.einstein_residual_bound
#print axioms ConditionalRealism.finite_closed_record_reversible
#print axioms ConditionalRealism.sharp_effect_constant
#print axioms ConditionalRealism.edge_completion
#print axioms ConditionalRealism.common_phase_region
#print axioms ConditionalRealism.only_equal_advances
#print axioms ConditionalRealism.closed_noise_weight
#print axioms ConditionalRealism.ray_tilt
#print axioms ConditionalRealism.closed_noise_ray
#print axioms ConditionalRealism.closed_stress_noise
#print axioms ConditionalRealism.classical_metric_response
#print axioms ConditionalRealism.response_requires_noise
#print axioms ConditionalRealism.least_heat
#print axioms ConditionalRealism.exchange
#print axioms ConditionalRealism.deformed_exact
#print axioms ConditionalRealism.slice_evolution
#print axioms ConditionalRealism.same_speed
#print axioms ConditionalRealism.lengths_suffice
#print axioms ConditionalRealism.tilt_invariant
#print axioms ConditionalRealism.metric_of_events
#print axioms ConditionalRealism.signature
#print axioms ConditionalRealism.energy_of_motion
#print axioms ConditionalRealism.perfect_fluid
#print axioms ConditionalRealism.rest_weight_needs_speed
#print axioms ConditionalRealism.no_smooth_evolution
#print axioms ConditionalRealism.region_ellipse
#print axioms ConditionalRealism.one_bit
#print axioms ConditionalRealism.all_reached
#print axioms ConditionalRealism.tilt_of_lapse
#print axioms ConditionalRealism.weighted_clocks
#print axioms ConditionalRealism.sound_fold
#print axioms ConditionalRealism.no_frame_independent_rate
#print axioms ConditionalRealism.boost_response
#print axioms ConditionalRealism.same_speed_matrix
#print axioms ConditionalRealism.matter_wave
#print axioms ConditionalRealism.clock_potential
#print axioms ConditionalRealism.clock_sound
#print axioms ConditionalRealism.convex_sound
#print axioms ConditionalRealism.concave_grows
#print axioms ConditionalRealism.tilt_is_a_number
#print axioms ConditionalRealism.no_hidden_order
#print axioms ConditionalRealism.curvForm_square
#print axioms ConditionalRealism.curvForm_injective
#print axioms ConditionalRealism.three_squares
#print axioms ConditionalRealism.four_form_polarization
#print axioms ConditionalRealism.einstein_kinetic
#print axioms ConditionalRealism.one_constant
#print axioms ConditionalRealism.rest_energy_over_inertia
#print axioms ConditionalRealism.fluid_is_scalar
#print axioms ConditionalRealism.tiltAlong_eq
#print axioms ConditionalRealism.quadratic_form_zero
#print axioms ConditionalRealism.no_constraint_on_rates
