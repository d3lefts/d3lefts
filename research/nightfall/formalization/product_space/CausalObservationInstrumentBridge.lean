import AdaptiveInstrumentWyner

/-! Real-coordinate bridge for finite complex density matrices.
The input-dependent controlled oracle is expanded as an actual matrix
sandwich. This supplies the coefficient representation used by
AdaptiveInstrumentDegree; positivity/trace-preservation of arbitrary
CP instrument trees and their final range endpoint still require the
physical cone instantiation. -/
namespace Nightfall.CausalObservation.InstrumentBridge
open Finset
open Nightfall.AdaptiveInstrument
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev RC (κ : Type) := κ × κ × Bool

def encode (M : Matrix κ κ ℂ) : RC κ → ℝ :=
  fun p => if p.2.2 then (M p.1 p.2.1).im else (M p.1 p.2.1).re

def decode (r : RC κ → ℝ) : Matrix κ κ ℂ :=
  fun i j => ⟨r (i,j,false), r (i,j,true)⟩

theorem encode_decode (r : RC κ → ℝ) : encode (decode r) = r := by
  funext p
  rcases p with ⟨i,j,b⟩
  cases b <;> rfl

theorem decode_encode (M : Matrix κ κ ℂ) : decode (encode M) = M := by
  ext i j <;> simp [decode,encode]

noncomputable def decodeLinear : (RC κ → ℝ) →ₗ[ℝ] Matrix κ κ ℂ where
  toFun := decode
  map_add' r s := by
    ext i j <;> simp [decode]
  map_smul' c r := by
    ext i j <;> simp [decode,Complex.smul_re,Complex.smul_im]

noncomputable def encodeLinear : Matrix κ κ ℂ →ₗ[ℝ] (RC κ → ℝ) where
  toFun := encode
  map_add' A B := by
    funext p
    rcases p with ⟨i,j,b⟩
    cases b <;> simp [encode]
  map_smul' c A := by
    funext p
    rcases p with ⟨i,j,b⟩
    cases b <;> simp [encode,Complex.smul_re,Complex.smul_im]

def coordBasis (p : RC κ) : RC κ → ℝ := fun q => if q = p then 1 else 0

theorem coordExpansion (r : RC κ → ℝ) :
    (∑ p, r p • coordBasis p) = r := by
  funext q
  simp [coordBasis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

noncomputable def realCoeff (L : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (k v : RC κ) : ℝ := encode (L (decode (coordBasis v))) k

theorem real_linear_update (L : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ)
    (M : Matrix κ κ ℂ) :
    encode (L M) = linear (realCoeff L) (encode M) := by
  let A := encodeLinear.comp (L.comp decodeLinear)
  have h := congrArg A (coordExpansion (encode M))
  rw [map_sum] at h
  funext k
  have hk := congrFun h k
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hk
  change (∑ v, encode M v * encode (L (decode (coordBasis v))) k) =
    encode (L (decode (encode M))) k at hk
  rw [decode_encode] at hk
  unfold linear realCoeff
  rw [← hk]
  apply Finset.sum_congr rfl
  intro v _
  ring

noncomputable def sandwichLinear (A B : Matrix κ κ ℂ) :
    Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ where
  toFun M := A * M * B.conjTranspose
  map_add' M N := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c M := by simp [Matrix.mul_smul,Matrix.smul_mul]

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

noncomputable def controlledMatrix (A : ι → α → Matrix κ κ ℂ) (x : ι → α) :
    Matrix κ κ ℂ := ∑ i, A i (x i)

theorem conjugate_sum (A : ι → Matrix κ κ ℂ) :
    (∑ i, A i).conjTranspose = ∑ i, (A i).conjTranspose := by
  ext k l
  simp [Matrix.conjTranspose_apply,Matrix.sum_apply,map_sum]

/-- Controlled query density update: two address indices, not four,
because the input-independent density is linear between the two
oracle factors. -/
theorem controlled_sandwich_expand (A : ι → α → Matrix κ κ ℂ)
    (x : ι → α) (M : Matrix κ κ ℂ) :
    controlledMatrix A x * M * (controlledMatrix A x).conjTranspose =
      ∑ i, ∑ j, A i (x i) * M * (A j (x j)).conjTranspose := by
  unfold controlledMatrix
  rw [conjugate_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

noncomputable def controlledCoeff (A : ι → α → Matrix κ κ ℂ)
    (i j : ι) (a b : α) : RC κ → RC κ → ℝ :=
  realCoeff (sandwichLinear (A i a) (A j b))

theorem actual_controlled_update (A : ι → α → Matrix κ κ ℂ)
    (x : ι → α) (M : Matrix κ κ ℂ) :
    encode (controlledMatrix A x*M*(controlledMatrix A x).conjTranspose) =
      queryUpdate (controlledCoeff A) x (encode M) := by
  rw [controlled_sandwich_expand]
  funext k
  change encodeLinear (∑ i, ∑ j, A i (x i)*M*(A j (x j)).conjTranspose) k = _
  simp only [map_sum,Finset.sum_apply]
  unfold queryUpdate
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun (real_linear_update (sandwichLinear (A i (x i)) (A j (x j))) M) k
  exact h

theorem actual_query_entry_degree (A : ι → α → Matrix κ κ ℂ)
    (M : (ι → α) → Matrix κ κ ℂ) (d : ℕ)
    (h : ∀ k, Degree d (fun x => encode (M x) k)) (k : RC κ) :
    Degree (d+2) (fun x =>
      encode (controlledMatrix A x * M x * (controlledMatrix A x).conjTranspose) k) := by
  have he : (fun x => encode (controlledMatrix A x * M x *
      (controlledMatrix A x).conjTranspose) k) =
      (fun x => queryUpdate (controlledCoeff A) x (encode (M x)) k) := by
    funext x
    exact congrFun (actual_controlled_update A x (M x)) k
  rw [he]
  exact query_degree (controlledCoeff A) (fun x => encode (M x)) d h k

#print axioms Nightfall.CausalObservation.InstrumentBridge.real_linear_update
#print axioms Nightfall.CausalObservation.InstrumentBridge.actual_controlled_update
#print axioms Nightfall.CausalObservation.InstrumentBridge.actual_query_entry_degree
end Nightfall.CausalObservation.InstrumentBridge
