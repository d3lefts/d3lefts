import CodeGenerators

namespace Nightfall.GeometryBeforeCoherence
open Finset
open scoped BigOperators ComplexOrder Matrix

-- General finite complex PSD matrix facts used by the stabilizer argument.
section Density
variable {X : Type} [Fintype X] [DecidableEq X]

def ket (a : X) : X → ℂ := fun x => if x=a then 1 else 0

theorem mulVec_ket (M : Matrix X X ℂ) (a x : X) :
    M.mulVec (ket a) x = M x a := by
  classical
  simp [Matrix.mulVec,dotProduct,ket,mul_ite]

theorem mulVec_diff (M : Matrix X X ℂ) (a b x : X) :
    M.mulVec (ket a-ket b) x = M x a-M x b := by
  classical
  simp [Matrix.mulVec,dotProduct,ket,Pi.sub_apply,mul_sub,
    Finset.sum_sub_distrib,mul_ite]

theorem qform_ket (M : Matrix X X ℂ) (a : X) :
    star (ket a) ⬝ᵥ M.mulVec (ket a) = M a a := by
  classical
  simp [dotProduct,ket,mulVec_ket,ite_mul]

theorem qform_diff (M : Matrix X X ℂ) (a b : X) :
    star (ket a-ket b) ⬝ᵥ M.mulVec (ket a-ket b) =
      M a a+M b b-M a b-M b a := by
  classical
  simp only [dotProduct,Pi.star_apply,Pi.sub_apply,mulVec_diff,star_sub,
    sub_mul,Finset.sum_sub_distrib,ket,apply_ite star,star_one,star_zero,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem zero_diagonal_column (M : Matrix X X ℂ) (hM : M.PosSemidef)
    (a : X) (h : M a a=0) : ∀ x, M x a=0 := by
  have hq : star (ket a) ⬝ᵥ M.mulVec (ket a)=0 := by rw [qform_ket,h]
  have hv := hM.dotProduct_mulVec_zero_iff.mp hq
  intro x
  have he := congrFun hv x
  simpa [mulVec_ket] using he

theorem zero_difference_columns (M : Matrix X X ℂ) (hM : M.PosSemidef)
    (a b : X) (h : M a a+M b b-M a b-M b a=0) :
    ∀ x, M x a=M x b := by
  have hq : star (ket a-ket b) ⬝ᵥ M.mulVec (ket a-ket b)=0 := by
    rw [qform_diff,h]
  have hv := hM.dotProduct_mulVec_zero_iff.mp hq
  intro x
  have he := congrFun hv x
  rw [mulVec_diff] at he
  exact sub_eq_zero.mp he

theorem complex_sum_zero_terms (f : X → ℂ) (hf : ∀ x, 0 ≤ f x)
    (hs : ∑ x, f x=0) : ∀ x, f x=0 := by
  intro x
  have hre : ∑ y, (f y).re=0 := by
    have h := congrArg Complex.re hs
    simpa using h
  have hz : (f x).re=0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => (Complex.nonneg_iff.mp (hf y)).1)).mp hre x (Finset.mem_univ x)
  have hi := (Complex.nonneg_iff.mp (hf x)).2
  exact Complex.ext (by simpa using hz) (by simpa using hi.symm)

theorem hermitian_entry (M : Matrix X X ℂ) (hM : M.PosSemidef) (a b : X) :
    M a b = star (M b a) := by
  have h := congrFun (congrFun hM.isHermitian b) a
  simpa [Matrix.conjTranspose_apply] using h.symm

/-- A diagonal parity check with vanishing forbidden mass forces the entire
forbidden column to vanish, without assuming the state is pure. -/
theorem forbidden_columns (M : Matrix X X ℂ) (hM : M.PosSemidef)
    (bad : X → Prop) [DecidablePred bad]
    (h : ∑ x, (if bad x then M x x else 0)=0) :
    ∀ a, bad a → ∀ x, M x a=0 := by
  have hz := complex_sum_zero_terms (fun x => if bad x then M x x else 0)
    (fun x => by split_ifs <;> first | exact hM.diag_nonneg | exact le_rfl) h
  intro a ha
  exact zero_diagonal_column M hM a (by simpa [ha] using hz a)

/-- If a permutation check has expectation one in a trace-one PSD state,
each column agrees with its permuted column. This is the positive-state
saturation argument for the actual X stabilizer, not a pure-state assumption. -/
theorem shift_check_columns (M : Matrix X X ℂ) (hM : M.PosSemidef)
    (p : X ≃ X) (hp : ∀ x, p (p x)=x)
    (htrace : ∑ x, M x x=1) (hexp : ∑ x, M x (p x)=1) :
    ∀ a x, M x a=M x (p a) := by
  classical
  let q : X → ℂ := fun x => M x x+M (p x) (p x)-M x (p x)-M (p x) x
  have hq : ∀ x, 0 ≤ q x := by
    intro x
    rw [show q x = star (ket x-ket (p x)) ⬝ᵥ M.mulVec (ket x-ket (p x)) by
      exact (qform_diff M x (p x)).symm]
    exact hM.dotProduct_mulVec_nonneg _
  have hperm (f : X → ℂ) : ∑ x, f (p x)=∑ x, f x := Equiv.sum_comp p f
  have hd : ∑ x, M (p x) (p x)=1 := (hperm (fun x => M x x)).trans htrace
  have he : ∑ x, M (p x) x=1 := by
    have hh := hperm (fun x => M x (p x))
    simp_rw [hp] at hh
    exact hh.trans hexp
  have hsum : ∑ x, q x=0 := by
    simp only [q,Finset.sum_sub_distrib,Finset.sum_add_distrib,htrace,hd,hexp,he]
    ring
  intro a x
  exact zero_difference_columns M hM a (p a) (complex_sum_zero_terms q hq hsum a) x

end Density

abbrev Config (n : ℕ) := Site n → ZMod 2

def codeMember (n : ℕ) (x : Config n) : Prop := ∃ w, eval n w=x

def shiftEquiv (n : ℕ) (w : Word n) : Config n ≃ Config n where
  toFun x := fun s => x s+eval n w s
  invFun x := fun s => x s+eval n w s
  left_inv x := by
    funext s
    have hh : ∀ a b : ZMod 2, a+b+b=a := by decide
    exact hh _ _
  right_inv x := by
    funext s
    have hh : ∀ a b : ZMod 2, a+b+b=a := by decide
    exact hh _ _

theorem shift_comp (n : ℕ) (a b : Word n) (x : Config n) :
    shiftEquiv n (add n a b) x = shiftEquiv n b (shiftEquiv n a x) := by
  funext s
  change x s+eval n (add n a b) s = (x s+eval n a s)+eval n b s
  rw [eval_add]
  ring

theorem all_shift_columns (n : ℕ) (M : Matrix (Config n) (Config n) ℂ)
    (hb : ∀ i : InfoSite n, ∀ x y, M x y=M x (shiftEquiv n (codeBasis n i) y))
    (w : Word n) : ∀ x y, M x y=M x (shiftEquiv n w y) := by
  have h := basis_spans n w
  induction h with
  | origin =>
    intro x y
    have he : shiftEquiv n (zero n) y=y := by
      funext s
      change y s+eval n (zero n) s=y s
      rw [eval_zero,_root_.add_zero]
    rw [he]
  | basis i => exact hb i
  | plus ha hb' iha ihb =>
    intro x y
    rw [shift_comp]
    exact (iha x y).trans (ihb x _)

noncomputable def canonicalDensity (n : ℕ) : Matrix (Config n) (Config n) ℂ := by
  classical
  exact fun x y => if codeMember n x ∧ codeMember n y then
    ((Fintype.card (Word n) : ℂ)⁻¹) else 0

/-- The stabilizer upper bound for arbitrary density matrices, expressed
using actual coordinate-line checks and minimum-weight code-basis shifts.
The remaining marginal-to-expectation bridge is separate. -/
theorem stabilizer_unique (n : ℕ) (M : Matrix (Config n) (Config n) ℂ)
    (hM : M.PosSemidef) (htrace : ∑ x, M x x=1)
    (hZ : ∀ s t u, coordinateLine n s t u →
      ∑ x, (if x s+x t≠x u then M x x else 0)=0)
    (hX : ∀ i : InfoSite n, ∑ x, M x (shiftEquiv n (codeBasis n i) x)=1) :
    M=canonicalDensity n := by
  classical
  have hz (y : Config n) (hy : ¬codeMember n y) : ∀ x, M x y=0 := by
    have hn : ¬LineChecks n y := fun h => hy ((line_checks_characterize_code n y).mp h)
    unfold LineChecks at hn
    push_neg at hn
    obtain ⟨s,t,u,hl,hbad⟩ := hn
    exact forbidden_columns M hM (fun x => x s+x t≠x u) (hZ s t u hl) y hbad
  have hb : ∀ i : InfoSite n, ∀ x y, M x y=M x (shiftEquiv n (codeBasis n i) y) := by
    intro i x y
    exact shift_check_columns M hM (shiftEquiv n (codeBasis n i))
      (shiftEquiv n (codeBasis n i)).left_inv htrace (hX i) y x
  let o : Config n := eval n (zero n)
  have hzero : codeMember n o := ⟨zero n,rfl⟩
  have hshift (w : Word n) : shiftEquiv n w o=eval n w := by
    funext s
    change eval n (zero n) s+eval n w s=eval n w s
    rw [eval_zero,_root_.zero_add]
  have hc (x y : Config n) (hy : codeMember n y) : M x y=M x o := by
    obtain ⟨w,rfl⟩ := hy
    have h := all_shift_columns n M hb w x o
    rw [hshift] at h
    exact h.symm
  have hr (x y : Config n) (hx : codeMember n x) : M x y=M o y := by
    rw [hermitian_entry M hM x y, hc y x hx,← hermitian_entry M hM o y]
  have hconstant (x y : Config n) (hx : codeMember n x) (hy : codeMember n y) :
      M x y=M o o := (hc x y hy).trans (hr x o hx)
  have hdiag (x : Config n) : M x x=if codeMember n x then M o o else 0 := by
    split_ifs with h
    · exact hconstant x x h h
    · exact hz x h x
  have hcard : (Finset.univ.filter (codeMember n)).card = Fintype.card (Word n) := by
    have he : Finset.univ.filter (codeMember n) = Finset.univ.image (eval n) := by
      ext x
      simp [codeMember]
    rw [he,Finset.card_image_of_injective _ (eval_injective n),Finset.card_univ]
  have hnorm : (Fintype.card (Word n) : ℂ)*M o o=1 := by
    rw [← hcard]
    rw [← htrace]
    simp_rw [hdiag]
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hn : (Fintype.card (Word n) : ℂ)≠0 := by
    rw [word_card]
    positivity
  have hentry : M o o=(Fintype.card (Word n) : ℂ)⁻¹ := by
    apply (mul_left_cancel₀ hn)
    rw [hnorm,mul_inv_cancel₀ hn]
  ext x y
  unfold canonicalDensity
  by_cases hx : codeMember n x <;> by_cases hy : codeMember n y
  · simp [hx,hy,hconstant x y hx hy,hentry]
  · simp [hx,hy,hz y hy x]
  · rw [hermitian_entry M hM x y,hz x hx y]
    simp [hx,hy]
  · simp [hx,hy,hz y hy x]

end Nightfall.GeometryBeforeCoherence
