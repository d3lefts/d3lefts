import PSDStatements
import FourierProof

namespace BranchMagic
open Matrix
open scoped ComplexOrder

private theorem star_basis {V : Type} [DecidableEq V] (x : V) :
    star (Pi.single x (1:ℂ) : V → ℂ) = Pi.single x 1 := by
  ext j
  by_cases h : j=x <;> simp [Pi.single_apply,h]

theorem psd_zero_diagonal : psdZeroDiagonal := by
  intro V instF instD A hA x hx y
  have hz : star (Pi.single x (1:ℂ) : V → ℂ) ⬝ᵥ
      A *ᵥ (Pi.single x (1:ℂ) : V → ℂ) = 0 := by
    rw [star_basis,Matrix.mulVec_single_one,single_one_dotProduct]
    exact hx
  have hcol := hA.dotProduct_mulVec_zero_iff.mp hz
  rw [Matrix.mulVec_single_one] at hcol
  have hy : A y x=0 := congrFun hcol y
  exact ⟨by rw [← hA.isHermitian.apply x y,hy,star_zero],hy⟩

private theorem unit_columns {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.PosSemidef)
    (hd : ∀ x, A x x=1) {x y : V} (hxy : A x y=1) :
    A.col x = A.col y := by
  have hyx : A y x=1 := by rw [← hA.isHermitian.apply y x,hxy,star_one]
  let u : V → ℂ := Pi.single x 1 - Pi.single y 1
  have hquad : star u ⬝ᵥ A *ᵥ u = 0 := by
    dsimp only [u]
    rw [star_sub,star_basis,star_basis,Matrix.mulVec_sub,
      Matrix.mulVec_single_one,Matrix.mulVec_single_one,
      sub_dotProduct,dotProduct_sub,dotProduct_sub]
    simp only [single_one_dotProduct,Matrix.col,Matrix.transpose_apply,hd,hxy,hyx]
    ring
  have hv := hA.dotProduct_mulVec_zero_iff.mp hquad
  dsimp only [u] at hv
  rw [Matrix.mulVec_sub,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hv
  exact sub_eq_zero.mp hv

private theorem generated_columns {V : Type} [AddCommGroup V]
    [Fintype V] [DecidableEq V] {A : Matrix V V ℂ}
    (hA : A.PosSemidef) (hd : ∀ x, A x x=1) {S : Set V}
    (hs : ∀ g ∈ S, ∀ x, A x (x+g)=1) :
    ∀ g ∈ AddSubgroup.closure S, ∀ x, A.col (x+g)=A.col x := by
  let H : AddSubgroup V :=
    { carrier := {g | ∀ x, A.col (x+g)=A.col x}
      zero_mem' := by simp
      add_mem' := by
        intro g h hg hh x
        rw [← add_assoc,hh (x+g),hg x]
      neg_mem' := by
        intro g hg x
        have he := hg (x + -g)
        rw [add_assoc,neg_add_cancel,add_zero] at he
        exact he.symm }
  have hle : AddSubgroup.closure S ≤ H := by
    apply (AddSubgroup.closure_le H).mpr
    intro g hg x
    exact (unit_columns hA hd (hs g hg x)).symm
  intro g hg
  exact hle hg

theorem psd_quotient : psdQuotient := by
  classical
  intro V Q instV instF instD S q A hq hf
  constructor
  · rintro ⟨hA,hd,hs⟩
    have hc (x y : V) (h : q x=q y) : A.col x=A.col y := by
      have hh := generated_columns hA hd hs (y-x) ((hf x y).mp h) x
      have he : x+(y-x)=y := by abel
      rw [he] at hh
      exact hh.symm
    have hr (x y z : V) (h : q x=q y) : A x z=A y z := by
      rw [← hA.isHermitian.apply x z,← hA.isHermitian.apply y z]
      exact congrArg star (congrFun (hc x y h) z)
    let r : Q → V := fun a => Classical.choose (hq a)
    have hright (a : Q) : q (r a)=a := Classical.choose_spec (hq a)
    refine ⟨A.submatrix r r,hA.submatrix r,fun a => hd (r a),?_⟩
    intro x y
    change A x y=A (r (q x)) (r (q y))
    calc
      _ = A (r (q x)) y := hr x _ y (hright _).symm
      _ = _ := congrFun (hc y _ (hright _).symm) (r (q x))
  · rintro ⟨Z,hZ,hd,he⟩
    have ha : A=Z.submatrix q q := by ext x y; exact he x y
    refine ⟨ha.symm ▸ hZ.submatrix q,fun x => (he x x).trans (hd (q x)),?_⟩
    intro g hg x
    have h : q x=q (x+g) := by
      apply (hf x (x+g)).mpr
      have hh : x+g-x=g := by abel
      rw [hh]
      exact AddSubgroup.subset_closure hg
    rw [he,← h,hd]

theorem psd_fourier_quotient : psdFourierQuotient := by
  classical
  intro V Q instV instF instD S q w vis A h₂ hq hf hw hvis
  constructor
  · rintro ⟨hA,hd,hm⟩
    have hs : ∀ g ∈ S, ∀ x, A x (x+g)=1 := by
      intro g hg x
      let f : V → ℂ := fun z => w g z * (A z (z+g)-1)
      have hz := (quotient_fourier V V id f h₂).mp (fun s => hm g s (hvis g hg s)) x
      have hsingle : (Finset.univ.filter (fun z : V => id z=x)) = {x} := by
        ext z
        simp
      rw [hsingle,Finset.sum_singleton] at hz
      change w g x * (A x (x+g)-1) = 0 at hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hw g x))
    obtain ⟨Z,hZ,hdiag,he⟩ := (psd_quotient V Q S q A hq hf).mp ⟨hA,hd,hs⟩
    refine ⟨Z,hZ,hdiag,he,?_⟩
    intro g s _ hv
    simpa only [he] using hm g s hv
  · rintro ⟨Z,hZ,hd,he,hm⟩
    obtain ⟨hA,hdiag,_⟩ := (psd_quotient V Q S q A hq hf).mpr ⟨Z,hZ,hd,he⟩
    refine ⟨hA,hdiag,?_⟩
    intro g s hv
    by_cases hg : g ∈ AddSubgroup.closure S
    · have hh (x : V) : q x=q (x+g) := by
        apply (hf x (x+g)).mpr
        have hh : x+g-x=g := by abel
        rwa [hh]
      simp [he,← hh,hd]
    · simpa only [he] using hm g s hg hv

end BranchMagic
