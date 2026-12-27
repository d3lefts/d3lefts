import ExecutableAffineEndpoint
import FrozenClosureEndpoint
import SplitChartMembership

open scoped BigOperators NumberField
open Nightfall.FiniteClassification Nightfall.PoweredClosure
open Module NumberField Height
namespace Nightfall.Flagship

variable {K J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype J]

theorem support_locus_iff {m d : ℕ} (T : Finset K) (a : J → Fin m → K)
    (α : Fin m → Fin d → ℕ) (S : Finset (Fin d)) (u : S → Kˣ) :
    affineBinomialLocus T a (affineMonomial α (assembleSupport S u)) ↔
      (fun i => (u i : K)) ∈
        fieldBinomialSet T (fun j (i : survivingIndex α S) => a j i)
          (fun (i : survivingIndex α S) (k : S) => α i k) := by
  unfold affineBinomialLocus
  rw [activeTerms_assemble]
  let R := survivingIndex α S
  have hm (i : R) : affineMonomial α (assembleSupport S u) i =
      ∏ k : S, (u k : K) ^ α i k := by
    have hi := (Finset.mem_filter.mp i.property).2
    unfold affineMonomial
    rw [monomial_on_assembled_support, if_pos hi]
  change binomialLocus T (fun j (i : R) => a j i)
      (fun i => affineMonomial α (assembleSupport S u) i) ↔ _
  rw [show (fun i : R => affineMonomial α (assembleSupport S u) i) =
    (fun i : R => ∏ k : S, (u k : K) ^ α i k) from funext hm]
  rfl

/-- Coverage of every split rational torsion coset in the affine variety,
    not only of points that happen to be high powers. -/
theorem executable_catalogue_covers_every_chart {m d : ℕ}
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ) (S : Finset (Fin d))
    (C : SplitCoset S K)
    (hC : ∀ i, NumberField.Units.torsionOrder K • C.phase i = 0)
    (hV : ∀ (u : S → Kˣ) j, MvPolynomial.eval
      (affinePad S (param C.paramPhase C.paramExponent u)) (presentationPolynomial pb r α j) = 0)
    (u : S → Kˣ) :
    ∃ p ∈ executableSupportedCatalogue pb c (presentationCoefficient pb r) α S,
      (fun k => param C.paramPhase C.paramExponent u (indexOf S k)) ∈ p.points := by
  let T := presentationRoots pb c
  let P := presentationPolynomial pb r α
  let Q : Set (S → K) := {z | ∀ j, MvPolynomial.eval (affinePad S z) (P j) = 0}
  let a := presentationCoefficient pb r
  let N := presentationThreshold pb c r
  let R := survivingIndex α S
  have ht := presentationRoots_eq_rootTable pb c hc
  have hcap : ∀ n, N ≤ n → ∀ x : S → Kˣ,
      (fun i => ((x i ^ n : Kˣ) : K)) ∈ Q →
      (fun i => ((x i ^ n : Kˣ) : K)) ∈ fieldBinomialSet T
        (fun j (i : R) => a j i) (fun (i : R) (k : S) => α i k) := by
    intro n hn x hx
    let H := fun j i => coordinateHeight (cauchyB c) (r j i)
    have hh (j : J) (i : Fin m) : absLogHeight₁ (a j i) ≤ H j i :=
      coordinateHeight_sound _ _ (powerBasis_generator_height_le pb c hc) _
    have hn' : effectiveThreshold (finrank ℚ K) (Fintype.card (Fin m))
        (discMajorant pb.dim (cauchyB c)) H ≤ n := by
      rw [PowerBasis.finrank pb, Fintype.card_fin]
      exact hn
    have hpos : 0 < n := (effectiveThreshold_pos pb.dim m
      (discMajorant pb.dim (cauchyB c)) H).trans_le hn
    have hp := supported_powers_assemble S x n hpos
    have hzero : ∀ j, ∑ i : Fin m, a j i *
        affineMonomial α (fun k => assembleSupport S x k ^ n) i = 0 := by
      intro j
      rw [← eval_presentationPolynomial pb r α j, hp]
      exact hx j
    have hloc := (computed_affine_capture a α H hh _ (computed_discr_bound pb c hc)
      (assembleSupport S x) n hn').mp hzero
    rw [← ht] at hloc
    have hsame : (fun k => assembleSupport S x k ^ n) =
        assembleSupport S (fun i => x i ^ n) := by
      rw [hp]
      rfl
    rw [hsame] at hloc
    exact (support_locus_iff T a α S (fun i => x i ^ n)).mp hloc

  have hgeom := rational_split_chart_subset T (fun j (i : R) => a j i)
    (fun (i : R) (k : S) => α i k) Q N C hC
    (by rintro _ ⟨w,rfl⟩; exact hV w) hcap
  let w := C.decode (fun i => (C.phase i).toMul) u
  have hp : (fun i => (w i : K)) = param C.paramPhase C.paramExponent u :=
    C.decode_param u
  have hw := hgeom (show (fun i => (w i : K)) ∈
    Set.range (param C.paramPhase C.paramExponent) from ⟨u,hp.symm⟩)
  obtain ⟨p,hp',hm⟩ := (executableSupportedCatalogue_exact pb c hc a α S w).mp
    ((support_locus_iff T a α S w).mpr hw)
  exact ⟨p,hp',by simpa only [congrFun hp] using hm⟩

/-- Every point of every computed support chart satisfies the original
    unpowered polynomial system, not just its high-powered instances. -/
theorem executable_catalogue_sound_on_support {m d : ℕ}
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ)
    (S : Finset (Fin d)) (u : S → Kˣ)
    (p : LaurentPiece K S.card)
    (hp : p ∈ executableSupportedCatalogue pb c (presentationCoefficient pb r) α S)
    (hu : (fun k => (u (indexOf S k) : K)) ∈ p.points) :
    ∀ j, MvPolynomial.eval (assembleSupport S u) (presentationPolynomial pb r α j) = 0 := by
  let a := presentationCoefficient pb r
  let v := affineMonomial α (assembleSupport S u)
  have h := (executableSupportedCatalogue_exact pb c hc a α S u).mpr ⟨p,hp,hu⟩
  have hzero := binomialLocus_sound (presentationRoots pb c)
    (fun j (i : activeTerms v) => a j i) (fun i => v i) h
  intro j
  rw [eval_presentationPolynomial]
  calc
    _ = ∑ i : activeTerms v, a j i * v i := by
      simpa only [pow_one] using sum_activeTerms (a j) v 1 (by decide)
    _ = 0 := hzero j

/-- On any support, the computed catalogue is precisely the union of
    the rational split torsion cosets contained in the affine variety. -/
theorem executable_catalogue_exact_torsion_locus {m d : ℕ}
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ)
    (S : Finset (Fin d)) (x : S → Kˣ) :
    (∃ p ∈ executableSupportedCatalogue pb c (presentationCoefficient pb r) α S,
      (fun k => (x (indexOf S k) : K)) ∈ p.points) ↔
    ∃ C : SplitCoset S K,
      (∀ i, NumberField.Units.torsionOrder K • C.phase i = 0) ∧
      (∀ (u : S → Kˣ) j, MvPolynomial.eval
        (affinePad S (param C.paramPhase C.paramExponent u)) (presentationPolynomial pb r α j) = 0) ∧
      C.Holds (torusPoint x) := by
  let T := presentationRoots pb c
  let a := presentationCoefficient pb r
  obtain ⟨Cs,hphase,hCs⟩ := affine_support_binomial_cosets T
    (mem_presentationRoots pb c hc) a α S
  constructor
  · intro hx
    obtain ⟨C,hC,hhold⟩ := (hCs x).mp
      ((executableSupportedCatalogue_exact pb c hc a α S x).mpr hx)
    refine ⟨C,hphase C hC,?_,hhold⟩
    intro u j
    let y := C.decode (fun i => (C.phase i).toMul) u
    have hpar : (fun i => (y i : K)) = param C.paramPhase C.paramExponent u :=
      C.decode_param u
    have hy : C.Holds (torusPoint y) := (C.holds_iff_chart y).mpr ⟨u,hpar.symm⟩
    have hycat := (executableSupportedCatalogue_exact pb c hc a α S y).mp
      ((hCs y).mpr ⟨C,hC,hy⟩)
    obtain ⟨p,hp,hy'⟩ := hycat
    rw [← hpar]
    exact executable_catalogue_sound_on_support pb c hc r α S y p hp hy' j
  · rintro ⟨C,hC,hV,hx⟩
    obtain ⟨u,hu⟩ := (C.holds_iff_chart x).mp hx
    obtain ⟨p,hp,hy⟩ := executable_catalogue_covers_every_chart pb c hc r α S C hC hV u
    exact ⟨p,hp,by simpa only [congrFun hu] using hy⟩

#print axioms executable_catalogue_exact_torsion_locus
#print axioms executable_catalogue_sound_on_support
#print axioms executable_catalogue_covers_every_chart
end Nightfall.Flagship
