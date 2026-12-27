import FrozenCollisionEndpoint
import SplitCosetClosure

open scoped NumberField BigOperators
open Nightfall.PoweredClosure Nightfall.FiniteClassification

namespace Nightfall.Flagship

variable {K D J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]

def poweredPolynomialSolutions (P : J → MvPolynomial D K) (n : ℕ) : Set (D → K) :=
  {z | ∃ x : D → K, (∀ j, MvPolynomial.eval (fun i => x i ^ n) (P j) = 0) ∧
    (fun i => x i ^ n) = z}

theorem supported_powers_assemble (S : Finset D) (u : S → Kˣ) (n : ℕ) (hn : 0 < n) :
    (fun i => assembleSupport S u i ^ n) = affinePad S (fun i => ((u i ^ n : Kˣ) : K)) := by
  funext i
  by_cases hi : i ∈ S
  · simp [assembleSupport, affinePad, hi]
  · simp [assembleSupport, affinePad, hi, zero_pow hn.ne']

/-- One catalogue works for every high exponent. The closure is the finite
    union of the closures of its accessible affine charts, with accessibility
    determined solely by gcd(n,q). -/
theorem presented_affine_poweredClosure
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial D K) :
    let N := polynomialThreshold pb.dim c P (coefficientCoordinates pb P)
    let q := NumberField.Units.torsionOrder K
    ∃ C : (S : Finset D) → Finset (SplitCoset S K),
      ∀ n, N ≤ n →
        affineClosure (poweredPolynomialSolutions P n) =
          {z | ∃ (S : Finset D) (k : SplitCoset S K), k ∈ C S ∧
            z ∈ affineClosure {a : D → K |
              admissible q (n.gcd q) k.fixedPhase ∧
              ∃ u : S → Kˣ, affinePad S (param k.paramPhase k.paramExponent u) = a}} := by
  classical
  dsimp only
  obtain ⟨C,hphase,hcapture⟩ := affine_polynomial_split_coset_capture pb c hc P
    (coefficientCoordinates pb P) (coefficientCoordinates_sound pb P)
  refine ⟨C, ?_⟩
  intro n hn
  have hpos : 0 < n := (polynomialThreshold_pos pb.dim c P _).trans_le hn
  let L := Σ S : Finset D, {k : SplitCoset S K // k ∈ C S}
  let A (l : L) : Set (D → K) := {z | ∃ x : l.1 → Kˣ,
    l.2.val.Holds (torusPoint (fun i => x i ^ n)) ∧
      affinePad l.1 (fun i => ((x i ^ n : Kˣ) : K)) = z}
  have hA : poweredPolynomialSolutions P n = {z | ∃ l : L, z ∈ A l} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      let S := coordinateSupport x
      let u := supportedUnits x
      have hxu : assembleSupport S u = x := assemble_supportedUnits x
      obtain ⟨k,hk,hs⟩ := (hcapture S u n hn).mp (by rw [hxu]; exact hx)
      exact ⟨⟨S,k,hk⟩,u,hs,(supported_powers_assemble S u n hpos).symm.trans
        (congrArg (fun y : D → K => fun i => y i ^ n) hxu)⟩
    · rintro ⟨⟨S,k,hk⟩,u,hu,hz⟩
      exact ⟨assembleSupport S u,(hcapture S u n hn).mpr ⟨k,hk,hu⟩,
        (supported_powers_assemble S u n hpos).trans hz⟩
  rw [hA, affineClosure_finite_family A]
  ext z
  constructor
  · rintro ⟨⟨S,k,hk⟩,h⟩
    refine ⟨S,k,hk,?_⟩
    change z ∈ affineClosure {z : D → K | ∃ x : S → Kˣ,
      k.Holds (torusPoint (fun i => x i ^ n)) ∧
        affinePad S (fun i => ((x i ^ n : Kˣ) : K)) = z} at h
    rwa [k.supported_powered_affineClosure S n hpos (hphase S k hk)] at h
  · rintro ⟨S,k,hk,h⟩
    refine ⟨⟨S,k,hk⟩,?_⟩
    change z ∈ affineClosure {z : D → K | ∃ x : S → Kˣ,
      k.Holds (torusPoint (fun i => x i ^ n)) ∧
        affinePad S (fun i => ((x i ^ n : Kˣ) : K)) = z}
    rwa [k.supported_powered_affineClosure S n hpos (hphase S k hk)]

#print axioms presented_affine_poweredClosure
end Nightfall.Flagship
