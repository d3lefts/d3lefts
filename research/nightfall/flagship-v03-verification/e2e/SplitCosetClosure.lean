import SplitCosets
import PowerCollisionDichotomy
import PoweredCosets

open scoped BigOperators
open Module Nightfall.PoweredClosure
namespace Nightfall.Flagship

set_option maxHeartbeats 1200000

variable {D K : Type} [Field K] [NumberField K] [Fintype D] [DecidableEq D]

noncomputable def SplitCoset.decode (C : SplitCoset D K) (v u : D → Kˣ) (j : D) : Kˣ :=
  ((C.basis.constr ℤ (fun i => Additive.ofMul (if i ∈ C.fixed then v i else u i)))
    ((Pi.basisFun ℤ D) j)).toMul

theorem SplitCoset.decode_char (C : SplitCoset D K) (v u : D → Kˣ) (i : D) :
    (torusPoint (C.decode v u) (C.basis i)).toMul = if i ∈ C.fixed then v i else u i := by
  let f : TorusCharacterPoint D K := C.basis.constr ℤ
    (fun j => Additive.ofMul (if j ∈ C.fixed then v j else u j))
  have h : torusPoint (C.decode v u) = f := by
    change (Pi.basisFun ℤ D).constr ℤ (fun j => f ((Pi.basisFun ℤ D) j)) = f
    exact (Pi.basisFun ℤ D).constr_self ℤ f
  rw [h]
  change (C.basis.constr ℤ
    (fun j => Additive.ofMul (if j ∈ C.fixed then v j else u j)) (C.basis i)).toMul = _
  rw [Basis.constr_basis]
  rfl

theorem SplitCoset.decode_all (C : SplitCoset D K) (x : D → Kˣ) :
    C.decode (fun i => (torusPoint x (C.basis i)).toMul)
      (fun i => (torusPoint x (C.basis i)).toMul) = x := by
  have h : C.basis.constr ℤ (fun i => torusPoint x (C.basis i)) = torusPoint x :=
    C.basis.constr_self ℤ _
  funext j
  simp only [SplitCoset.decode, ite_self]
  change ((C.basis.constr ℤ (fun i => torusPoint x (C.basis i))) ((Pi.basisFun ℤ D) j)).toMul = _
  rw [h, torusPoint, Basis.constr_basis]
  rfl

theorem SplitCoset.decode_pow (C : SplitCoset D K) (v u : D → Kˣ) (n : ℕ) :
    C.decode (fun i => v i ^ n) (fun i => u i ^ n) = fun j => (C.decode v u j) ^ n := by
  have h : C.basis.constr ℤ (fun i => Additive.ofMul
      (if i ∈ C.fixed then v i ^ n else u i ^ n)) =
      n • C.basis.constr ℤ (fun i => Additive.ofMul
        (if i ∈ C.fixed then v i else u i)) := by
    apply C.basis.ext
    intro i
    rw [Basis.constr_basis]
    change _ = n • (C.basis.constr ℤ (fun i => Additive.ofMul
      (if i ∈ C.fixed then v i else u i))) (C.basis i)
    rw [Basis.constr_basis]
    split_ifs <;> rfl
  funext j
  simp only [SplitCoset.decode, h]
  rfl

noncomputable def SplitCoset.paramPhase (C : SplitCoset D K) (j : D) : K :=
  ∏ i ∈ C.fixed, ((C.phase i).toMul ^ C.basis.repr ((Pi.basisFun ℤ D) j) i : Kˣ).val

noncomputable def SplitCoset.paramExponent (C : SplitCoset D K) (j i : D) : ℤ :=
  if i ∈ C.fixed then 0 else C.basis.repr ((Pi.basisFun ℤ D) j) i

theorem SplitCoset.decode_param (C : SplitCoset D K) (u : D → Kˣ) :
    (fun j => ((C.decode (fun i => (C.phase i).toMul) u j : Kˣ) : K)) =
      param C.paramPhase C.paramExponent u := by
  classical
  funext j
  simp only [SplitCoset.decode, Basis.constr_apply_fintype, toMul_sum,
    toMul_zsmul, Units.coe_prod]
  unfold param SplitCoset.paramPhase SplitCoset.paramExponent
  let e := C.basis.repr ((Pi.basisFun ℤ D) j)
  change (∏ i : D, (((if i ∈ C.fixed then (C.phase i).toMul else u i) ^ e i : Kˣ) : K)) =
    (∏ i ∈ C.fixed, (((C.phase i).toMul ^ e i : Kˣ) : K)) *
      ∏ i : D, ((u i ^ (if i ∈ C.fixed then 0 else e i) : Kˣ) : K)
  have hfilter : Finset.univ.filter (fun i => i ∈ C.fixed) = C.fixed := by
    ext i
    simp
  calc
    _ = (∏ i ∈ C.fixed, (((C.phase i).toMul ^ e i : Kˣ) : K)) *
          ∏ i ∈ Finset.univ.filter (fun i => i ∉ C.fixed), ((u i ^ e i : Kˣ) : K) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ C.fixed)
        (fun i => (((if i ∈ C.fixed then (C.phase i).toMul else u i) ^ e i : Kˣ) : K)), hfilter]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        simp [hi]
      · apply Finset.prod_congr rfl
        intro i hi
        simp [(Finset.mem_filter.mp hi).2]
    _ = _ := by
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ C.fixed),
        hfilter]
      trans (1 : K) * ∏ i ∈ Finset.univ.filter (fun i => i ∉ C.fixed), ((u i ^ e i : Kˣ) : K)
      · simp
      · congr 1
        · symm
          apply Finset.prod_eq_one
          intro i hi
          simp [hi]
        · apply Finset.prod_congr rfl
          intro i hi
          simp [(Finset.mem_filter.mp hi).2]

#print axioms SplitCoset.decode_param
end Nightfall.Flagship

namespace Nightfall.Flagship

variable {D K : Type} [Field K] [NumberField K] [Fintype D] [DecidableEq D]

noncomputable def SplitCoset.fixedPhase (C : SplitCoset D K) (i : D) : Kˣ :=
  if i ∈ C.fixed then (C.phase i).toMul else 1

theorem SplitCoset.decode_fixed_congr (C : SplitCoset D K) (v w u : D → Kˣ)
    (h : ∀ i ∈ C.fixed, v i = w i) : C.decode v u = C.decode w u := by
  have he : (fun i => if i ∈ C.fixed then v i else u i) =
      (fun i => if i ∈ C.fixed then w i else u i) := by
    funext i
    split_ifs with hi
    · exact h i hi
    · rfl
  exact congrArg (fun a : D → Kˣ => fun j : D =>
    ((C.basis.constr ℤ (fun i => Additive.ofMul (a i))) ((Pi.basisFun ℤ D) j)).toMul) he

private theorem tpoint_pow (x : D → Kˣ) (n : ℕ) :
    torusPoint (fun i => x i ^ n) = n • torusPoint x := by
  apply (Pi.basisFun ℤ D).ext
  intro i
  change (Pi.basisFun ℤ D).constr ℤ (fun j => Additive.ofMul (x j ^ n))
      ((Pi.basisFun ℤ D) i) =
    n • (Pi.basisFun ℤ D).constr ℤ (fun j => Additive.ofMul (x j)) ((Pi.basisFun ℤ D) i)
  rw [Basis.constr_basis, Basis.constr_basis]
  rfl

theorem SplitCoset.powered_points_iff (C : SplitCoset D K) (n : ℕ) (z : D → K) :
    (∃ x : D → Kˣ, C.Holds (torusPoint (fun i => x i ^ n)) ∧
      (fun i => ((x i ^ n : Kˣ) : K)) = z) ↔
    ∃ v u : D → Kˣ, (∀ i, v i ^ n = C.fixedPhase i) ∧
      param C.paramPhase C.paramExponent (fun i => u i ^ n) = z := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    let w (i : D) := (torusPoint x (C.basis i)).toMul
    let v (i : D) := if i ∈ C.fixed then w i else 1
    have hv (i : D) : v i ^ n = C.fixedPhase i := by
      by_cases hi : i ∈ C.fixed
      · have h := hx i hi
        rw [tpoint_pow] at h
        change n • torusPoint x (C.basis i) = C.phase i at h
        have hh := congrArg (fun t : Additive Kˣ => t.toMul) h
        change w i ^ n = (C.phase i).toMul at hh
        simpa only [v, SplitCoset.fixedPhase, if_pos hi] using hh
      · simp [v, SplitCoset.fixedPhase, hi]
    refine ⟨v,w,hv,?_⟩
    rw [← C.decode_param]
    have hdec : C.decode (fun i => (C.phase i).toMul) (fun i => w i ^ n) =
        C.decode (fun i => w i ^ n) (fun i => w i ^ n) := by
      apply C.decode_fixed_congr
      intro i hi
      simpa [v, SplitCoset.fixedPhase, hi] using (hv i).symm
    rw [hdec, C.decode_pow, C.decode_all]
  · rintro ⟨v,u,hv,hu⟩
    let x := C.decode v u
    refine ⟨x,?_,?_⟩
    · intro i hi
      apply Additive.toMul.injective
      change (torusPoint (fun j => (C.decode v u j) ^ n) (C.basis i)).toMul = _
      rw [← C.decode_pow, C.decode_char, if_pos hi, hv i]
      simp [SplitCoset.fixedPhase, hi]
    · rw [← C.decode_param] at hu
      change (fun i => (((C.decode v u i) ^ n : Kˣ) : K)) = z
      have hdecode := congrArg (fun a : D → Kˣ => fun i : D => (a i : K))
        (C.decode_pow v u n)
      rw [← hdecode]
      have hdec : C.decode (fun i => v i ^ n) (fun i => u i ^ n) =
          C.decode (fun i => (C.phase i).toMul) (fun i => u i ^ n) := by
        apply C.decode_fixed_congr
        intro i hi
        simpa [SplitCoset.fixedPhase, hi] using hv i
      rwa [hdec]

theorem SplitCoset.powered_affineClosure (C : SplitCoset D K) (n : ℕ) (hn : 0 < n)
    (hc : ∀ i, NumberField.Units.torsionOrder K • C.phase i = 0) :
    affineClosure {z | ∃ x : D → Kˣ, C.Holds (torusPoint (fun i => x i ^ n)) ∧
      (fun i => ((x i ^ n : Kˣ) : K)) = z} =
    affineClosure {z | admissible (NumberField.Units.torsionOrder K)
        (n.gcd (NumberField.Units.torsionOrder K)) C.fixedPhase ∧
      ∃ u : D → Kˣ, param C.paramPhase C.paramExponent u = z} := by
  let q := NumberField.Units.torsionOrder K
  have hfinite (i : D) : IsOfFinOrder (C.fixedPhase i) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨q,NumberField.Units.torsionOrder_pos K,?_⟩
    by_cases hi : i ∈ C.fixed
    · simpa [SplitCoset.fixedPhase, hi, q] using congrArg Additive.toMul (hc i)
    · simp [SplitCoset.fixedPhase, hi]
  have hq (u : Kˣ) (h : IsOfFinOrder u) : u ^ q = 1 := by
    apply Units.ext
    exact Nightfall.PoweredClosure.numberField_torsion_annihilates (u : K)
      ((Units.coeHom K).isOfFinOrder h)
  have h1 : {z | ∃ x : D → Kˣ, C.Holds (torusPoint (fun i => x i ^ n)) ∧
      (fun i => ((x i ^ n : Kˣ) : K)) = z} =
      poweredNormalImage (fun _ : Unit => C.paramPhase) (fun _ => C.paramExponent)
        (fun _ => C.fixedPhase) n := by
    ext z
    rw [Set.mem_setOf_eq, C.powered_points_iff]
    exact ⟨fun ⟨v,u,hv,hu⟩ => ⟨(),v,u,hv,hu⟩, fun ⟨_,v,u,hv,hu⟩ => ⟨v,u,hv,hu⟩⟩
  rw [h1, poweredNormalImage_closure _ _ _ q n hn (fun _ => hfinite) hq]
  congr 1
  ext z
  exact ⟨fun ⟨_,h,u,hu⟩ => ⟨h,u,hu⟩, fun ⟨h,u,hu⟩ => ⟨(),h,u,hu⟩⟩

#print axioms SplitCoset.powered_points_iff
#print axioms SplitCoset.powered_affineClosure
end Nightfall.Flagship

namespace Nightfall.Flagship
open Nightfall.PoweredClosure

variable {D K : Type} [Field K] [NumberField K] [Fintype D] [DecidableEq D]

/-- Extend a chart from a chosen support to affine space, using honest zeros. -/
def affinePad (S : Finset D) (x : S → K) (j : D) : K :=
  if h : j ∈ S then x ⟨j,h⟩ else 0

theorem affinePad_param (S : Finset D) (a : S → K) (E : S → S → ℤ) (u : S → Kˣ) :
    affinePad S (param a E u) =
    param (affinePad S a) (fun j i => if h : j ∈ S then E ⟨j,h⟩ i else 0) u := by
  funext j
  by_cases hj : j ∈ S <;> simp [affinePad, param, hj]

theorem SplitCoset.supported_powered_affineClosure (S : Finset D)
    (C : SplitCoset S K) (n : ℕ) (hn : 0 < n)
    (hc : ∀ i, NumberField.Units.torsionOrder K • C.phase i = 0) :
    affineClosure {z : D → K | ∃ x : S → Kˣ, C.Holds (torusPoint (fun i => x i ^ n)) ∧
      affinePad S (fun i => ((x i ^ n : Kˣ) : K)) = z} =
    affineClosure {z : D → K | admissible (NumberField.Units.torsionOrder K)
        (n.gcd (NumberField.Units.torsionOrder K)) C.fixedPhase ∧
      ∃ u : S → Kˣ, affinePad S (param C.paramPhase C.paramExponent u) = z} := by
  let q := NumberField.Units.torsionOrder K
  let A := affinePad S C.paramPhase
  let E (j : D) (i : S) : ℤ := if h : j ∈ S then C.paramExponent ⟨j,h⟩ i else 0
  have hfinite (i : S) : IsOfFinOrder (C.fixedPhase i) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨q,NumberField.Units.torsionOrder_pos K,?_⟩
    by_cases hi : i ∈ C.fixed
    · simpa [SplitCoset.fixedPhase, hi, q] using congrArg Additive.toMul (hc i)
    · simp [SplitCoset.fixedPhase, hi]
  have hq (u : Kˣ) (h : IsOfFinOrder u) : u ^ q = 1 := by
    apply Units.ext
    exact Nightfall.PoweredClosure.numberField_torsion_annihilates (u : K)
      ((Units.coeHom K).isOfFinOrder h)
  have hpad (u : S → Kˣ) : affinePad S (param C.paramPhase C.paramExponent u) = param A E u :=
    affinePad_param S _ _ u
  have h1 : {z : D → K | ∃ x : S → Kˣ, C.Holds (torusPoint (fun i => x i ^ n)) ∧
      affinePad S (fun i => ((x i ^ n : Kˣ) : K)) = z} =
      poweredNormalImage (fun _ : Unit => A) (fun _ => E) (fun _ => C.fixedPhase) n := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨v,u,hv,hu⟩ := (C.powered_points_iff n _).mp ⟨x,hx,rfl⟩
      exact ⟨(),v,u,hv,(hpad _).symm.trans (congrArg (affinePad S) hu)⟩
    · rintro ⟨_,v,u,hv,hu⟩
      obtain ⟨x,hx,he⟩ := (C.powered_points_iff n _).mpr ⟨v,u,hv,rfl⟩
      exact ⟨x,hx,(congrArg (affinePad S) he).trans ((hpad _).trans hu)⟩
  rw [h1, poweredNormalImage_closure _ _ _ q n hn (fun _ => hfinite) hq]
  congr 1
  ext z
  exact ⟨fun ⟨_,h,u,hu⟩ => ⟨h,u,(hpad _).trans hu⟩,
    fun ⟨h,u,hu⟩ => ⟨(),h,u,(hpad _).symm.trans hu⟩⟩

/-- A finite affine union can be closed chartwise. A product of separating
    polynomials excludes any point outside all individual closures. -/
theorem affineClosure_finite_family {L : Type*} [Fintype L] (A : L → Set (D → K)) :
    affineClosure {x | ∃ l, x ∈ A l} = {x | ∃ l, x ∈ affineClosure (A l)} := by
  classical
  ext z
  constructor
  · intro hz
    by_contra h
    have sep (l : L) : ∃ P : MvPolynomial D K,
        (∀ x ∈ A l, MvPolynomial.eval x P = 0) ∧ MvPolynomial.eval z P ≠ 0 := by
      have hl : z ∉ affineClosure (A l) := fun hm => h ⟨l,hm⟩
      by_contra hex
      exact hl (fun P hP => Classical.byContradiction (fun hPz => hex ⟨P,hP,hPz⟩))
    choose P hvan hnot using sep
    have hz₀ := hz (∏ l : L, P l) (by
      intro x hx
      obtain ⟨l,hl⟩ := hx
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ l) (hvan _ _ hl))
    rw [map_prod] at hz₀
    exact (Finset.prod_ne_zero_iff.mpr (fun l _ => hnot l)) hz₀
  · rintro ⟨l,hl⟩
    exact fun P hP => hl P (fun x hx => hP x ⟨l,hx⟩)

#print axioms SplitCoset.supported_powered_affineClosure
#print axioms affineClosure_finite_family
end Nightfall.Flagship
