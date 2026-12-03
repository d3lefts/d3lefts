import GEWalshSeedData
import GEOrbitRealization

/-! Realize the small-orbit certificate as actual integer Walsh transforms
on the 16-bit tensor space. The proof uses orbit transport, exact XOR
convolution, and the transpose action on the binary dot product. -/
namespace Nightfall.GEv6
open Finset
abbrev Mask16 := BitVec 16

def maskXorEquiv (x : Mask16) : Mask16 ≃ Mask16 where
  toFun := fun y => x ^^^ y
  invFun := fun y => x ^^^ y
  left_inv := by intro y; rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  right_inv := by intro y; rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

def maskOrbitEquiv (g : Fin 11) : Mask16 ≃ Mask16 where
  toFun := orbitGenerator g.val
  invFun := orbitGenerator g.val
  left_inv := orbitGenerator_involutive g.val g.isLt
  right_inv := orbitGenerator_involutive g.val g.isLt

/-- Coordinate swaps and factor swaps are self-transpose. The transpose
of a binary shear is its conjugate by the corresponding coordinate swap. -/
def maskAdjointEquiv (g : Fin 11) : Mask16 ≃ Mask16 :=
  match g.val with
  | 1 => (maskOrbitEquiv 0).trans ((maskOrbitEquiv 1).trans (maskOrbitEquiv 0))
  | 3 => (maskOrbitEquiv 2).trans ((maskOrbitEquiv 3).trans (maskOrbitEquiv 2))
  | 5 => (maskOrbitEquiv 4).trans ((maskOrbitEquiv 5).trans (maskOrbitEquiv 4))
  | 7 => (maskOrbitEquiv 6).trans ((maskOrbitEquiv 7).trans (maskOrbitEquiv 6))
  | _ => maskOrbitEquiv g

def OrbitInvariantInt (f : Mask16 → ℤ) : Prop :=
  ∀ g < 11, ∀ x, f (orbitGenerator g x) = f x

theorem maskAdjoint_invariant (f : Mask16 → ℤ) (hf : OrbitInvariantInt f)
    (g : Fin 11) (x : Mask16) : f (maskAdjointEquiv g x) = f x := by
  have h (j : Fin 11) (z : Mask16) : f (maskOrbitEquiv j z) = f z :=
    hf j.val j.isLt z
  fin_cases g <;> simp [maskAdjointEquiv,h]

/-- A symbolic identity on all 32 input bits. No sampling of input
masks and no native evaluation axiom is used. -/
@[simp] theorem maskBit_false : maskBit false = 0 := rfl
@[simp] theorem maskBit_true : maskBit true = 1 := rfl

theorem maskDot_adjoint (g : Fin 11) (x y : Mask16) :
    maskDot x (orbitGenerator g.val y) = maskDot (maskAdjointEquiv g x) y := by
  fin_cases g <;>
    simp [maskAdjointEquiv,maskOrbitEquiv,orbitGenerator,maskDot,
      BitVec.getLsbD_ofNat,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
      maskBit_xor,maskBit_and] <;> ring

theorem maskSign_adjoint (g : Fin 11) (x y : Mask16) :
    maskWalshSign x (orbitGenerator g.val y) =
      maskWalshSign (maskAdjointEquiv g x) y := by
  have h := maskDot_adjoint g x y
  rw [← maskDot_eq_parity,← maskDot_eq_parity] at h
  exact congrArg (fun b => if b then (-1:ℤ) else 1) (maskBit_injective h)

noncomputable def maskWalsh (f : Mask16 → ℤ) (y : Mask16) : ℤ :=
  ∑ x, f x * maskWalshSign x y

noncomputable def maskConvolution (f h : Mask16 → ℤ) (y : Mask16) : ℤ :=
  ∑ x, f x * h (x ^^^ y)

theorem maskWalsh_convolution (f h : Mask16 → ℤ) (y : Mask16) :
    maskWalsh (maskConvolution f h) y = maskWalsh f y * maskWalsh h y := by
  classical
  unfold maskWalsh maskConvolution
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  have he := Equiv.sum_comp (maskXorEquiv x)
    (fun z => f x * h (x ^^^ z) * maskWalshSign z y)
  rw [← he]
  apply Finset.sum_congr rfl
  intro z _
  change f x * h (x ^^^ (x ^^^ z)) * maskWalshSign (x ^^^ z) y =
    (f x * maskWalshSign x y) * (h z * maskWalshSign z y)
  rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,maskWalshSign_xor]
  ring

theorem maskWalsh_invariant (f : Mask16 → ℤ) (hf : OrbitInvariantInt f) :
    OrbitInvariantInt (maskWalsh f) := by
  classical
  intro g hg y
  let j : Fin 11 := ⟨g,hg⟩
  change maskWalsh f (orbitGenerator j.val y) = maskWalsh f y
  unfold maskWalsh
  simp_rw [maskSign_adjoint j]
  have he := Equiv.sum_comp (maskAdjointEquiv j) (fun x => f x * maskWalshSign x y)
  rw [← he]
  apply Finset.sum_congr rfl
  intro x _
  rw [maskAdjoint_invariant f hf j x]

theorem maskConvolution_invariant (f h : Mask16 → ℤ)
    (hf : OrbitInvariantInt f) (hh : OrbitInvariantInt h) :
    OrbitInvariantInt (maskConvolution f h) := by
  classical
  intro g hg y
  let j : Fin 11 := ⟨g,hg⟩
  unfold maskConvolution
  have he := Equiv.sum_comp (maskOrbitEquiv j) (fun x =>
    f x * h (x ^^^ orbitGenerator g y))
  rw [← he]
  apply Finset.sum_congr rfl
  intro x _
  change f (orbitGenerator g x) * h (orbitGenerator g x ^^^ orbitGenerator g y) =
    f x * h (x ^^^ y)
  rw [hf g hg,← orbitGenerator_xor g hg,hh g hg]

theorem invariant_at_representative (f : Mask16 → ℤ) (hf : OrbitInvariantInt f)
    (x : Mask16) : f x = f (orbitRepresentative (orbitIndex x)) := by
  have h := orbit_parent_transport orbitIndex orbitDistance orbitParent
    orbitRepresentative orbitGenerator orbit_root orbit_parent_facts
    (fun y => f y = f x) (by
      intro g hg y
      rw [hf g hg]) x
  exact (h.mp rfl).symm

theorem walsh_seed_properties (i : ℕ) (hi : i ∈ walshSeeds) :
    (walshSeedList i).Nodup ∧ orbitRepresentative i ∈ walshSeedList i ∧
    (∀ x ∈ walshSeedList i, orbitIndex x = i) ∧
    (∀ x ∈ walshSeedList i, ∀ g < 11, orbitGenerator g x ∈ walshSeedList i) := by
  have h := walsh_seed_checked i hi
  unfold walshSeedCheck at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hN : (walshSeedList i).Nodup := by tauto
  have hR : orbitRepresentative i ∈ walshSeedList i := by tauto
  have hL : (walshSeedList i).all (fun x => decide (orbitIndex x = i) &&
      (List.range 11).all (fun g => trieMember 16 (trieOfList (walshSeedList i))
        (orbitGenerator g x).toNat)) = true := by tauto
  refine ⟨hN,hR,?_,?_⟩
  · intro x hx
    have he := List.all_eq_true.mp hL x hx
    exact of_decide_eq_true (Bool.and_eq_true.mp he).1
  · intro x hx g hg
    have he := (Bool.and_eq_true.mp (List.all_eq_true.mp hL x hx)).2
    exact (trieOfList_correct (walshSeedList i) (orbitGenerator g x)).mp
      (List.all_eq_true.mp he g (List.mem_range.mpr hg))

/-- The listed small orbit is neither an underapproximation nor an
overapproximation. Checked closure and the decreasing parent transport
identify it with the full actual orbit of the representative. -/
theorem walsh_seed_exact (i : ℕ) (hi : i ∈ walshSeeds) (x : Mask16) :
    x ∈ walshSeedList i ↔ orbitIndex x = i := by
  have hp := walsh_seed_properties i hi
  constructor
  · exact hp.2.2.1 x
  · intro hx
    have H := orbit_parent_transport orbitIndex orbitDistance orbitParent
      orbitRepresentative orbitGenerator orbit_root orbit_parent_facts
      (fun x => x ∈ walshSeedList i) (by
        intro g hg y
        constructor
        · exact fun h => hp.2.2.2 y h g hg
        · intro h
          have h' := hp.2.2.2 (orbitGenerator g y) h g hg
          rwa [orbitGenerator_involutive g hg y] at h') x
    apply H.mpr
    rw [hx]
    exact hp.2.1

def maskOrbitIndicator (i : ℕ) (x : Mask16) : ℤ :=
  if orbitIndex x = i then 1 else 0

theorem orbitIndicator_invariant (i : ℕ) : OrbitInvariantInt (maskOrbitIndicator i) := by
  intro g hg x
  unfold maskOrbitIndicator
  rw [orbit_index_invariant g hg]

theorem seed_compute_eq_walsh (i : ℕ) (hi : i ∈ walshSeeds) (y : Mask16) :
    maskWalsh (maskOrbitIndicator i) y = walshSeedCompute i y := by
  classical
  let S := (walshSeedList i).toFinset
  unfold maskWalsh walshSeedCompute
  calc
    _ = ∑ x ∈ S, maskOrbitIndicator i x * maskWalshSign x y := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hn : orbitIndex x ≠ i := by
        intro h
        exact hx (List.mem_toFinset.mpr ((walsh_seed_exact i hi x).mpr h))
      simp [maskOrbitIndicator,hn]
    _ = ∑ x ∈ S, maskWalshSign x y := by
      apply Finset.sum_congr rfl
      intro x hx
      have he := (walsh_seed_exact i hi x).mp (List.mem_toFinset.mp hx)
      simp [maskOrbitIndicator,he]
    _ = _ := List.sum_toFinset _ (walsh_seed_properties i hi).1

theorem seed_walsh_realized (i : ℕ) (hi : i ∈ walshSeeds) (y : Mask16) :
    maskWalsh (maskOrbitIndicator i) y = walshSeedValue i (orbitIndex y) := by
  rw [invariant_at_representative _ (maskWalsh_invariant _ (orbitIndicator_invariant i)) y,
    seed_compute_eq_walsh i hi]
  have h := seed_values_checked i hi
  unfold seedValuesCheck at h
  exact of_decide_eq_true (List.all_eq_true.mp h (orbitIndex y)
    (List.mem_range.mpr (orbit_index_bound y)))

noncomputable def maskBasisFunction (b : Fin 30) : Mask16 → ℤ :=
  maskConvolution (maskOrbitIndicator (walshBasisPair b.val).1)
    (maskOrbitIndicator (walshBasisPair b.val).2)

theorem maskBasis_invariant (b : Fin 30) : OrbitInvariantInt (maskBasisFunction b) :=
  maskConvolution_invariant _ _ (orbitIndicator_invariant _) (orbitIndicator_invariant _)

theorem maskBasis_compute (b : Fin 30) (y : Mask16) :
    maskBasisFunction b y = walshBasisCompute b.val y := by
  classical
  let i := (walshBasisPair b.val).1
  let j := (walshBasisPair b.val).2
  have hi : i ∈ walshSeeds := (basis_seed_members b).1
  let S := (walshSeedList i).toFinset
  change (∑ x, maskOrbitIndicator i x * maskOrbitIndicator j (x ^^^ y)) =
    ((walshSeedList i).map (fun x => if orbitIndex (x ^^^ y) = j then (1:ℤ) else 0)).sum
  calc
    _ = ∑ x ∈ S, maskOrbitIndicator i x * maskOrbitIndicator j (x ^^^ y) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hn : orbitIndex x ≠ i := by
        intro h
        exact hx (List.mem_toFinset.mpr ((walsh_seed_exact i hi x).mpr h))
      simp [maskOrbitIndicator,hn]
    _ = ∑ x ∈ S, (if orbitIndex (x ^^^ y) = j then (1:ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      have he := (walsh_seed_exact i hi x).mp (List.mem_toFinset.mp hx)
      simp [maskOrbitIndicator,he]
    _ = _ := List.sum_toFinset _ (walsh_seed_properties i hi).1

theorem maskBasis_realized (b : Fin 30) (y : Mask16) :
    maskBasisFunction b y = walshBasisValue b.val (orbitIndex y) := by
  rw [invariant_at_representative _ (maskBasis_invariant b) y,maskBasis_compute]
  have h := basis_values_checked b
  unfold basisValuesCheck at h
  exact of_decide_eq_true (List.all_eq_true.mp h (orbitIndex y)
    (List.mem_range.mpr (orbit_index_bound y)))

theorem maskBasis_walsh_realized (b : Fin 30) (y : Mask16) :
    maskWalsh (maskBasisFunction b) y =
      walshSeedValue (walshBasisPair b.val).1 (orbitIndex y) *
      walshSeedValue (walshBasisPair b.val).2 (orbitIndex y) := by
  unfold maskBasisFunction
  rw [maskWalsh_convolution,seed_walsh_realized _ (basis_seed_members b).1,
    seed_walsh_realized _ (basis_seed_members b).2]

def maskCertificate (c : Fin 5) (x : Mask16) : ℤ :=
  walshCertWeight c.val (orbitIndex x)

theorem certificate_convolution_representation (c : Fin 5) (x : Mask16) :
    walshCertDenominator c.val * maskCertificate c x =
      ∑ b : Fin 30, walshCertCoefficient c.val b.val * maskBasisFunction b x := by
  simp_rw [maskBasis_realized]
  exact cert_pointwise_row c ⟨orbitIndex x,orbit_index_bound x⟩

/-- Every entry of every one of the five original certificate columns is
the actual integer Walsh transform of its actual orbit weight function.
The proof uses only 30 exact convolution basis rows and ten small seed
orbits, rather than a quadratic-size transform or unchecked table. -/
theorem all_five_walsh_realized (c : Fin 5) (y : Mask16) :
    maskWalsh (maskCertificate c) y = walshCertExpected c.val (orbitIndex y) := by
  classical
  let D := walshCertDenominator c.val
  have hD : D ≠ 0 := cert_den_nonzero c
  have H : D * maskWalsh (maskCertificate c) y =
      D * walshCertExpected c.val (orbitIndex y) := by
    calc
      _ = ∑ x : Mask16, (D*maskCertificate c x)*maskWalshSign x y := by
        unfold maskWalsh
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = ∑ x : Mask16, (∑ b : Fin 30,
          walshCertCoefficient c.val b.val * maskBasisFunction b x)*maskWalshSign x y := by
        apply Finset.sum_congr rfl
        intro x _
        rw [show D*maskCertificate c x = _ from certificate_convolution_representation c x]
      _ = ∑ b : Fin 30, walshCertCoefficient c.val b.val *
          maskWalsh (maskBasisFunction b) y := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        unfold maskWalsh
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        simp_rw [maskBasis_walsh_realized]
        exact (cert_spectral_row c ⟨orbitIndex y,orbit_index_bound y⟩).symm
  exact (mul_right_inj' hD).mp H

end Nightfall.GEv6
