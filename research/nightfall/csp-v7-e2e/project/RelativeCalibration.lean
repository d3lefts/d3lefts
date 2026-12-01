import Mathlib

namespace Nightfall.CSP.V7.RelativeCalibration

/-! Theorem 7.1, source candidate. All noise and parameters are real Euclidean.
The estimator is arbitrary (not assumed linear). No bounded prior on a.
The finite-dimensional argument uses a grounded subspace, not a numerical inverse. -/

noncomputable section

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def Balanced (B : E →ₗ[ℝ] F) (c : E) : Prop :=
  ∀ a, B a = 0 → inner ℝ a c = 0

def Identifiable (B : E →ₗ[ℝ] F) (c : E) : Prop :=
  ∀ a b, B a = B b → inner ℝ a c = inner ℝ b c

def UniformError (B : E →ₗ[ℝ] F) (c : E) (ε R : ℝ) (g : F → ℝ) : Prop :=
  ∀ a e, ‖e‖ ≤ ε → |g (B a + e) - inner ℝ a c| ≤ R

theorem identifiable_iff_balanced (B : E →ₗ[ℝ] F) (c : E) :
    Identifiable B c ↔ Balanced B c := by
  constructor
  · intro h a ha
    simpa using h a 0 (by simpa using ha)
  · intro h a b hab
    have hh := h (a-b) (by rw [map_sub, hab, sub_self])
    rw [inner_sub_left] at hh
    linarith

private theorem inner_separates (x y : E)
    (h : ∀ a : E, inner ℝ a x = inner ℝ a y) : x = y := by
  have hz : inner ℝ (x-y) (x-y) = 0 := by
    rw [inner_sub_right, h (x-y), sub_self]
  rw [real_inner_self_eq_norm_sq] at hz
  have hn : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Reduced Laplacian is positive definite on any actual grounded complement. -/
theorem grounded_energy (B : E →ₗ[ℝ] F) (G : Submodule ℝ E)
    (hi : Function.Injective (B.comp G.subtype)) (u : G) (hu : u ≠ 0) :
    0 < inner ℝ u (((B.comp G.subtype).adjoint.comp (B.comp G.subtype)) u) := by
  let b := B.comp G.subtype
  change 0 < inner ℝ u (b.adjoint (b u))
  rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hne : b u ≠ 0 := by
    intro h
    apply hu
    apply hi
    simpa [b] using h
  have hp : 0 < ‖b u‖ := norm_pos_iff.mpr hne
  positivity

/-- Solve the reduced normal equations, then recover all omitted equations
from annihilation of ker B and the fact that grounding preserves each edge. -/
theorem grounded_solve (B : E →ₗ[ℝ] F) (c : E) (G : Submodule ℝ E)
    (hi : Function.Injective (B.comp G.subtype))
    (hg : ∀ a : E, ∃ u : G, B (u : E) = B a)
    (hc : Balanced B c) :
    ∃ u : G, B.adjoint (B (u : E)) = c := by
  let b : G →ₗ[ℝ] F := B.comp G.subtype
  let L : G →ₗ[ℝ] G := b.adjoint.comp b
  have hL : Function.Injective L := by
    change Function.Injective (b.adjoint ∘ b)
    exact (LinearMap.adjoint_comp_self_injective_iff b).2 hi
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hL) (G.subtype.adjoint c)
  refine ⟨u, inner_separates _ _ ?_⟩
  intro a
  obtain ⟨v, hv⟩ := hg a
  have hk : B (a-(v:E)) = 0 := by rw [map_sub, hv, sub_self]
  have hcv := hc _ hk
  rw [inner_sub_left] at hcv
  have hred : inner ℝ v (b.adjoint (b u)) = inner ℝ v (G.subtype.adjoint c) := by
    change inner ℝ v (L u) = _
    rw [hu]
  rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right] at hred
  change inner ℝ (B (v:E)) (B (u:E)) = inner ℝ (v:E) c at hred
  rw [LinearMap.adjoint_inner_right, ← hv, hred]
  linarith

/-- Orthogonality to ker B*; Pythagoras gives unique minimum norm. -/
theorem minimum_edge_solution (B : E →ₗ[ℝ] F) (c u : E)
    (hu : B.adjoint (B u) = c) (z : F) (hz : B.adjoint z = c) :
    ‖B u‖ ≤ ‖z‖ ∧ (‖B u‖ = ‖z‖ → z = B u) := by
  have hk : B.adjoint (z-B u) = 0 := by rw [map_sub, hz, hu, sub_self]
  have ho : inner ℝ (B u) (z-B u) = 0 := by
    rw [← LinearMap.adjoint_inner_right, hk, inner_zero_right]
  have ho' : inner ℝ (z-B u) (B u) = 0 := by
    rw [real_inner_comm, ho]
  have hp : ‖z‖^2 = ‖B u‖^2 + ‖z-B u‖^2 := by
    have hdecomp : B u + (z-B u) = z := by abel
    calc
      ‖z‖^2 = inner ℝ z z := (real_inner_self_eq_norm_sq z).symm
      _ = inner ℝ (B u + (z-B u)) (B u + (z-B u)) := by rw [hdecomp]
      _ = ‖B u‖^2 + ‖z-B u‖^2 := by
        rw [inner_add_left, inner_add_right, inner_add_right, ho, ho',
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
  constructor
  · by_contra h
    have hh : ‖z‖ < ‖B u‖ := lt_of_not_ge h
    nlinarith [sq_nonneg ‖z-B u‖, norm_nonneg z, norm_nonneg (B u)]
  · intro h
    have hn : ‖z-B u‖ = 0 := by rw [h] at hp; nlinarith [norm_nonneg (z-B u)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- An attained uniform bound and a lower bound for every estimator:
equivalent to the infimum of worst-case absolute error in (14). -/
theorem sharp_error (B : E →ₗ[ℝ] F) (c u : E) (ε : ℝ) (he : 0 ≤ ε)
    (hu : B.adjoint (B u) = c) :
    UniformError B c ε (ε*‖B u‖) (fun y => inner ℝ y (B u)) ∧
    ∀ (g : F → ℝ) (R : ℝ), UniformError B c ε R g → ε*‖B u‖ ≤ R := by
  let w := B u
  have ht (a : E) : inner ℝ a c = inner ℝ (B a) w := by
    rw [← hu, LinearMap.adjoint_inner_right]
  constructor
  · intro a e hnoise
    change |inner ℝ (B a + e) w - inner ℝ a c| ≤ ε*‖w‖
    rw [ht, inner_add_left, add_sub_cancel_left]
    exact (abs_real_inner_le_norm e w).trans (mul_le_mul_of_nonneg_right hnoise (norm_nonneg w))
  · intro g R hg
    have hR : 0 ≤ R := (abs_nonneg _).trans (hg 0 0 (by simpa using he))
    change ε*‖w‖ ≤ R
    by_cases hw : w = 0
    · simpa [hw] using hR
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let t : ℝ := ε / ‖w‖
    have ht0 : 0 ≤ t := div_nonneg he (le_of_lt hn)
    have hprod : t*‖w‖ = ε := div_mul_cancel₀ _ (ne_of_gt hn)
    have hnoise : ‖t • w‖ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hprod]
    have hplus := hg (t • u) (-(t • w)) (by simpa using hnoise)
    have hminus := hg (-(t • u)) (t • w) hnoise
    have hv : inner ℝ (t • u) c = ε*‖w‖ := by
      rw [ht, map_smul, real_inner_smul_left]
      change t*inner ℝ w w = _
      rw [real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, hprod]
    have hdata1 : B (t • u) + -(t • w) = 0 := by rw [map_smul]; change t • w + -(t • w) = 0; abel
    have hdata2 : B (-(t • u)) + t • w = 0 := by rw [map_neg, map_smul]; change -(t • w) + t • w = 0; abel
    rw [hdata1, hv] at hplus
    rw [hdata2, inner_neg_left, hv] at hminus
    have p := abs_le.mp hplus
    have m := abs_le.mp hminus
    linarith [p.1, m.2]

/-- Order-theoretic minimax endpoint: the least attainable uniform error
over all functions on the observation space, not merely linear estimators. -/
theorem least_uniform_error (B : E →ₗ[ℝ] F) (c u : E) (ε : ℝ) (he : 0 ≤ ε)
    (hu : B.adjoint (B u) = c) :
    IsLeast {R : ℝ | ∃ g : F → ℝ, UniformError B c ε R g} (ε*‖B u‖) := by
  obtain ⟨hupper, hlower⟩ := sharp_error B c u ε he hu
  refine ⟨⟨fun y => inner ℝ y (B u), hupper⟩, ?_⟩
  intro R hR
  obtain ⟨g, hg⟩ := hR
  exact hlower g R hg

/-- A nonzero component total gives infinite worst-case error, already at zero noise. -/
theorem unbounded_error (B : E →ₗ[ℝ] F) (c : E) (ε : ℝ) (he : 0 ≤ ε)
    (hc : ¬ Balanced B c) (g : F → ℝ) (R : ℝ) :
    ∃ a : E, R < |g (B a) - inner ℝ a c| := by
  classical
  unfold Balanced at hc
  push_neg at hc
  obtain ⟨v, hv, hvc⟩ := hc
  let t : ℝ := (|g 0| + |R| + 1) / inner ℝ v c
  have htc : t * inner ℝ v c = |g 0| + |R| + 1 := div_mul_cancel₀ _ hvc
  refine ⟨t • v, ?_⟩
  rw [map_smul, hv, smul_zero, real_inner_smul_left, htc]
  have h1 := le_abs_self (g 0)
  have h2 := le_abs_self R
  have h3 := neg_le_abs (g 0 - (|g 0| + |R| + 1))
  linarith

/-- Identification with any Moore–Penrose inverse P: B P B = B and
(B P)* = B P are sufficient for the identifiable targets. -/
theorem pseudoinverse_identification (B : E →ₗ[ℝ] F) (P : F →ₗ[ℝ] E)
    (c u : E) (hu : B.adjoint (B u) = c)
    (hBPB : ∀ a, B (P (B a)) = B a)
    (hself : (B.comp P).adjoint = B.comp P) :
    P.adjoint c = B u := by
  apply inner_separates
  intro y
  rw [LinearMap.adjoint_inner_right, ← hu, LinearMap.adjoint_inner_right]
  have hh := LinearMap.adjoint_inner_right (B.comp P) y (B u)
  rw [hself] at hh
  change inner ℝ y (B (P (B u))) = inner ℝ (B (P y)) (B u) at hh
  rw [hBPB u] at hh
  exact hh.symm

/-! Graph layer: edge labels, loops and parallel edges are permitted. A root map
is supplied with a path from each vertex to its root and is constant across edges.
This is a representation of a rooted connected-component partition. -/

section Graph

variable {V I : Type*} [Fintype V] [Fintype I]
abbrev Vec (J : Type*) := EuclideanSpace ℝ J

inductive Reach (tail head : I → V) : V → V → Prop
  | refl (v) : Reach tail head v v
  | edge (i) : Reach tail head (tail i) (head i)
  | symm {v w} : Reach tail head v w → Reach tail head w v
  | trans {v w z} : Reach tail head v w → Reach tail head w z → Reach tail head v z

theorem path_constant (tail head : I → V) (a : V → ℝ)
    (h : ∀ i, a (head i) = a (tail i)) {v w : V}
    (p : Reach tail head v w) : a v = a w := by
  induction p with
  | refl => rfl
  | edge i => exact (h i).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def incidence (tail head : I → V) : Vec V →ₗ[ℝ] Vec I where
  toFun a := WithLp.toLp 2 (fun i => a (head i) - a (tail i))
  map_add' a b := by ext i; change (a (head i)+b (head i))-(a (tail i)+b (tail i)) = _; change _ = (a (head i)-a (tail i))+(b (head i)-b (tail i)); ring
  map_smul' t a := by ext i; change t*a (head i)-t*a (tail i) = t*(a (head i)-a (tail i)); ring

theorem incidence_kernel (tail head : I → V) (root : V → V)
    (hroot : ∀ i, root (head i) = root (tail i))
    (hpath : ∀ v, Reach tail head (root v) v) (a : Vec V) :
    incidence tail head a = 0 ↔ ∀ v, a v = a (root v) := by
  constructor
  · intro h v
    have he (i : I) : a (head i) = a (tail i) := by
      have hi := congrArg (fun x : Vec I => x i) h
      change a (head i)-a (tail i) = 0 at hi
      exact sub_eq_zero.mp hi
    exact (path_constant tail head (fun x => a x) he (hpath v)).symm
  · intro h
    ext i
    change a (head i)-a (tail i) = 0
    rw [h (head i), h (tail i), hroot i, sub_self]

def ground (root : V → V) : Submodule ℝ (Vec V) where
  carrier := {a | ∀ v, a (root v) = 0}
  zero_mem' := by intro v; rfl
  add_mem' := by intro a b ha hb v; change a (root v)+b (root v)=0; rw [ha v, hb v, add_zero]
  smul_mem' := by intro t a ha v; change t*a (root v)=0; rw [ha v, mul_zero]

theorem ground_preserves (tail head : I → V) (root : V → V)
    (hid : ∀ v, root (root v) = root v)
    (hroot : ∀ i, root (head i) = root (tail i)) :
    ∀ a : Vec V, ∃ u : ground root, incidence tail head (u : Vec V) = incidence tail head a := by
  intro a
  let u : Vec V := WithLp.toLp 2 (fun v => a v-a (root v))
  have hu : u ∈ ground root := by
    intro v
    change a (root v)-a (root (root v))=0
    rw [hid v, sub_self]
  refine ⟨⟨u,hu⟩, ?_⟩
  ext i
  change (a (head i)-a (root (head i)))-(a (tail i)-a (root (tail i))) = a (head i)-a (tail i)
  rw [hroot i]
  ring

theorem ground_injective (tail head : I → V) (root : V → V)
    (hroot : ∀ i, root (head i) = root (tail i))
    (hpath : ∀ v, Reach tail head (root v) v) :
    Function.Injective ((incidence tail head).comp (ground root).subtype) := by
  intro a b hab
  apply Subtype.ext
  have h : incidence tail head ((a : Vec V)-(b : Vec V)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hab
  have hk := (incidence_kernel tail head root hroot hpath _).mp h
  ext v
  have hv := hk v
  change (a : Vec V) v-(b : Vec V) v = (a : Vec V) (root v)-(b : Vec V) (root v) at hv
  have ha : (a : Vec V) (root v) = 0 := a.property v
  have hb : (b : Vec V) (root v) = 0 := b.property v
  rw [ha,hb,sub_self] at hv
  exact sub_eq_zero.mp hv

def ComponentSums (root : V → V) (c : Vec V) : Prop := by
  classical
  exact ∀ r : V, (∑ v : V, if root v = r then c v else 0) = 0

private theorem vec_inner (a c : Vec V) :
    inner ℝ a c = ∑ v : V, a v*c v := by
  simp [PiLp.inner_apply, Real.inner_apply, mul_comm]

/-- Component balance is exactly annihilation of the incidence kernel. -/
theorem component_sums_iff (tail head : I → V) (root : V → V)
    (hroot : ∀ i, root (head i) = root (tail i))
    (hpath : ∀ v, Reach tail head (root v) v) (c : Vec V) :
    ComponentSums root c ↔ Balanced (incidence tail head) c := by
  classical
  constructor
  · intro hc a ha
    have h := (incidence_kernel tail head root hroot hpath a).mp ha
    rw [vec_inner]
    calc
      (∑ v : V, a v*c v) = ∑ v : V, a (root v)*c v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← h v]
      _ = ∑ v : V, ∑ r : V, a r*(if root v = r then c v else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        simp only [mul_ite, mul_zero]
        simp [eq_comm]
      _ = ∑ r : V, ∑ v : V, a r*(if root v = r then c v else 0) := Finset.sum_comm
      _ = 0 := by simp_rw [← Finset.mul_sum, hc, mul_zero]; simp
  · intro hc r
    let a : Vec V := WithLp.toLp 2 (fun v => if root v = r then 1 else 0)
    have ha : incidence tail head a = 0 := by
      ext i
      change (if root (head i)=r then (1:ℝ) else 0)-(if root (tail i)=r then 1 else 0)=0
      rw [hroot i, sub_self]
    have hz := hc a ha
    rw [vec_inner] at hz
    change (∑ v : V, (if root v=r then (1:ℝ) else 0)*c v) = 0 at hz
    simpa [ite_mul] using hz

/-- Full graph endpoint in attained-error form, including the nonidentifiable
case. The pseudoinverse formula is separately identified above. -/
theorem relative_area_minimax (tail head : I → V) (root : V → V)
    (hid : ∀ v, root (root v) = root v)
    (hroot : ∀ i, root (head i) = root (tail i))
    (hpath : ∀ v, Reach tail head (root v) v)
    (c : Vec V) (ε : ℝ) (he : 0 ≤ ε) :
    (Identifiable (incidence tail head) c ↔ ComponentSums root c) ∧
    (ComponentSums root c → ∃ u : ground root,
      (incidence tail head).adjoint (incidence tail head (u : Vec V)) = c ∧
      UniformError (incidence tail head) c ε (ε*‖incidence tail head (u : Vec V)‖)
        (fun y => inner ℝ y (incidence tail head (u : Vec V))) ∧
      ∀ g R, UniformError (incidence tail head) c ε R g → ε*‖incidence tail head (u : Vec V)‖ ≤ R) ∧
    (¬ ComponentSums root c → ∀ g R, ∃ a : Vec V,
      R < |g (incidence tail head a) - inner ℝ a c|) := by
  have hc := component_sums_iff tail head root hroot hpath c
  refine ⟨(identifiable_iff_balanced _ _).trans hc.symm, ?_, ?_⟩
  · intro h
    obtain ⟨u, hu⟩ := grounded_solve (incidence tail head) c (ground root)
      (ground_injective tail head root hroot hpath) (ground_preserves tail head root hid hroot) (hc.mp h)
    exact ⟨u, hu, sharp_error _ _ _ ε he hu⟩
  · intro h g R
    exact unbounded_error _ _ ε he (fun hb => h (hc.mpr hb)) g R

/-- Printed pseudoinverse endpoint for any P satisfying the relevant
Moore–Penrose equations. No pseudoinverse properties are assumed of B itself. -/
theorem relative_area_minimax_mp (tail head : I → V) (root : V → V)
    (hid : ∀ v, root (root v) = root v)
    (hroot : ∀ i, root (head i) = root (tail i))
    (hpath : ∀ v, Reach tail head (root v) v)
    (c : Vec V) (ε : ℝ) (he : 0 ≤ ε) (hc : ComponentSums root c)
    (P : Vec I →ₗ[ℝ] Vec V)
    (hBPB : ∀ a, incidence tail head (P (incidence tail head a)) = incidence tail head a)
    (hself : ((incidence tail head).comp P).adjoint = (incidence tail head).comp P) :
    IsLeast {R : ℝ | ∃ g : Vec I → ℝ, UniformError (incidence tail head) c ε R g}
      (ε*‖P.adjoint c‖) := by
  obtain ⟨u, hu, _⟩ := (relative_area_minimax tail head root hid hroot hpath c ε he).2.1 hc
  rw [pseudoinverse_identification (incidence tail head) P c (u : Vec V) hu hBPB hself]
  exact least_uniform_error _ _ _ ε he hu

end Graph
end
end Nightfall.CSP.V7.RelativeCalibration
