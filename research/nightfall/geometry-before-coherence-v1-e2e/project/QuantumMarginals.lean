import DensityUniqueness

namespace Nightfall.GeometryBeforeCoherence
open Finset
open scoped BigOperators ComplexOrder Matrix

abbrev LocalConfig {n : ℕ} (S : Finset (Site n)) :=
  ({i : Site n // i ∈ S}) → ZMod 2

def restrictConfig {n : ℕ} (S : Finset (Site n)) (x : Config n) :
    LocalConfig S := fun i => x i.1

def outsideEq {n : ℕ} (S : Finset (Site n)) (x y : Config n) : Prop :=
  ∀ i ∉ S, x i=y i

/-- Actual reduced matrix coefficient: sum over a common complement
configuration. No purity restriction on M. -/
noncomputable def reducedMatrix {n : ℕ} (S : Finset (Site n))
    (M : Matrix (Config n) (Config n) ℂ) :
    Matrix (LocalConfig S) (LocalConfig S) ℂ := by
  classical
  exact fun a b => ∑ x : Config n, ∑ y : Config n,
    if restrictConfig S x=a ∧ restrictConfig S y=b ∧ outsideEq S x y
    then M x y else 0

noncomputable def localExpectation {n : ℕ} (S : Finset (Site n))
    (M : Matrix (Config n) (Config n) ℂ)
    (K : LocalConfig S → LocalConfig S → ℂ) : ℂ := by
  classical
  exact ∑ x : Config n, ∑ y : Config n,
    if outsideEq S x y then K (restrictConfig S x) (restrictConfig S y)*M x y else 0

section Fiber
variable {A X : Type} [Fintype A] [Fintype X] [DecidableEq A]

theorem sum_fiber_weight (f : X → A) (w : X → ℂ) (K : A → ℂ) :
    (∑ a, K a*(∑ x, if f x=a then w x else 0)) =
      ∑ x, K (f x)*w x := by
  classical
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro a ha hne
    simp [Ne.symm hne]
  · simp

end Fiber

theorem reduced_expectation {n : ℕ} (S : Finset (Site n))
    (M : Matrix (Config n) (Config n) ℂ)
    (K : LocalConfig S → LocalConfig S → ℂ) :
    (∑ a, ∑ b, K a b*reducedMatrix S M a b) = localExpectation S M K := by
  classical
  let f : Config n × Config n → LocalConfig S × LocalConfig S :=
    fun xy => (restrictConfig S xy.1,restrictConfig S xy.2)
  let w : Config n × Config n → ℂ :=
    fun xy => if outsideEq S xy.1 xy.2 then M xy.1 xy.2 else 0
  have h := sum_fiber_weight f w (fun ab => K ab.1 ab.2)
  rw [Fintype.sum_prod_type] at h
  simp_rw [Fintype.sum_prod_type] at h
  unfold f w at h
  unfold reducedMatrix localExpectation
  simpa only [Prod.mk.injEq,ite_and,mul_ite,mul_zero] using h

theorem local_expectation_equal {n : ℕ} (S : Finset (Site n))
    (M N : Matrix (Config n) (Config n) ℂ)
    (h : reducedMatrix S M=reducedMatrix S N)
    (K : LocalConfig S → LocalConfig S → ℂ) :
    localExpectation S M K=localExpectation S N K := by
  rw [← reduced_expectation,← reduced_expectation,h]

-- Marginal equality up to a given order, in actual matrix entries.
def SameMarginals (n k : ℕ) (M N : Matrix (Config n) (Config n) ℂ) : Prop :=
  ∀ S : Finset (Site n), S.card≤k → reducedMatrix S M=reducedMatrix S N

theorem diag_forbidden_expectation {n : ℕ} (S : Finset (Site n))
    (M : Matrix (Config n) (Config n) ℂ)
    (bad : LocalConfig S → Prop) [DecidablePred bad] :
    localExpectation S M (fun a b => if a=b ∧ bad a then 1 else 0) =
      ∑ x, if bad (restrictConfig S x) then M x x else 0 := by
  classical
  unfold localExpectation
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single x]
  · by_cases h : bad (restrictConfig S x) <;> simp [outsideEq,h]
  · intro y hy hne
    by_cases ho : outsideEq S x y
    · have hr : restrictConfig S x≠restrictConfig S y := by
        intro he
        apply hne
        funext i
        by_cases hi : i∈S
        · exact (congrFun he ⟨i,hi⟩).symm
        · exact (ho i hi).symm
      simp [ho,hr]
    · simp [ho]
  · simp

theorem marginal_Z_check (n : ℕ) (M N : Matrix (Config n) (Config n) ℂ)
    (k : ℕ) (hk : 3≤k) (h : SameMarginals n k M N)
    (s t u : Site n) :
    (∑ x, if x s+x t≠x u then M x x else 0) =
      ∑ x, if x s+x t≠x u then N x x else 0 := by
  classical
  let S : Finset (Site n) := {s,t,u}
  have hS : S.card≤k := by
    have hh : S.card≤3 := by
      unfold S
      calc
        _ ≤ ({t,u} : Finset (Site n)).card+1 := Finset.card_insert_le _ _
        _ ≤ (({u} : Finset (Site n)).card+1)+1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    exact hh.trans hk
  let bad : LocalConfig S → Prop :=
    fun a => a ⟨s,by simp [S]⟩+a ⟨t,by simp [S]⟩≠a ⟨u,by simp [S]⟩
  have he := local_expectation_equal S M N (h S hS)
    (fun a b => if a=b ∧ bad a then 1 else 0)
  rw [diag_forbidden_expectation,diag_forbidden_expectation] at he
  simpa [bad,restrictConfig] using he

noncomputable def shiftSupport (n : ℕ) (w : Word n) : Finset (Site n) := by
  classical
  exact Finset.univ.filter (fun i => eval n w i≠0)

theorem shift_support_card (n : ℕ) (w : Word n) :
    (shiftSupport n w).card=physicalWeight n w := by
  classical
  unfold shiftSupport physicalWeight
  rw [← Finset.sum_filter]
  simp only [Finset.card_eq_sum_ones]
  congr 1
  ext i
  simp

theorem local_shift_expectation (n : ℕ) (w : Word n)
    (M : Matrix (Config n) (Config n) ℂ) :
    localExpectation (shiftSupport n w) M
      (fun a b => if b=(fun i => a i+eval n w i.1) then 1 else 0) =
      ∑ x, M x (shiftEquiv n w x) := by
  classical
  unfold localExpectation
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single (shiftEquiv n w x)]
  · have ho : outsideEq (shiftSupport n w) x (shiftEquiv n w x) := by
      intro i hi
      have hz : eval n w i=0 := by simpa [shiftSupport] using hi
      simp [shiftEquiv,hz]
    have hr : restrictConfig (shiftSupport n w) (shiftEquiv n w x)=
        (fun i => restrictConfig (shiftSupport n w) x i+eval n w i.1) := rfl
    simp [ho,hr]
  · intro y hy hne
    by_cases ho : outsideEq (shiftSupport n w) x y
    · have hr : restrictConfig (shiftSupport n w) y≠
          (fun i => restrictConfig (shiftSupport n w) x i+eval n w i.1) := by
        intro h
        apply hne
        funext i
        by_cases hi : i∈shiftSupport n w
        · exact congrFun h ⟨i,hi⟩
        · have hz : eval n w i=0 := by simpa [shiftSupport] using hi
          change y i=x i+eval n w i
          rw [hz,_root_.add_zero]
          exact (ho i hi).symm
      simp [ho,hr]
    · simp [ho]
  · simp

theorem marginal_X_check (n k : ℕ) (M N : Matrix (Config n) (Config n) ℂ)
    (h : SameMarginals n k M N) (w : Word n) (hw : physicalWeight n w≤k) :
    (∑ x, M x (shiftEquiv n w x)) =
      ∑ x, N x (shiftEquiv n w x) := by
  classical
  have hS : (shiftSupport n w).card≤k := by rw [shift_support_card]; exact hw
  have he := local_expectation_equal (shiftSupport n w) M N (h _ hS)
    (fun a b => if b=(fun i => a i+eval n w i.1) then 1 else 0)
  rwa [local_shift_expectation,local_shift_expectation] at he

theorem canonical_Z (n : ℕ) (s t u : Site n) (hl : coordinateLine n s t u) :
    (∑ x : Config n, if x s+x t≠x u then canonicalDensity n x x else 0)=0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  by_cases h : codeMember n x
  · obtain ⟨w,rfl⟩ := h
    have he := eval_line_checks n w s t u hl
    simp [he]
  · simp [canonicalDensity,h]

theorem code_member_shift (n : ℕ) (w : Word n) (x : Config n) :
    codeMember n (shiftEquiv n w x) ↔ codeMember n x := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨add n a w,?_⟩
    funext s
    rw [eval_add,congrFun ha s]
    change x s+eval n w s+eval n w s=x s
    exact (show ∀ a b : ZMod 2, a+b+b=a by decide) _ _
  · rintro ⟨a,rfl⟩
    refine ⟨add n a w,?_⟩
    funext s
    exact eval_add n a w s

theorem code_member_card (n : ℕ) :
    (Finset.univ.filter (codeMember n)).card=Fintype.card (Word n) := by
  classical
  have he : Finset.univ.filter (codeMember n)=Finset.univ.image (eval n) := by
    ext x
    simp [codeMember]
  rw [he,Finset.card_image_of_injective _ (eval_injective n),Finset.card_univ]

theorem canonical_X (n : ℕ) (w : Word n) :
    (∑ x : Config n, canonicalDensity n x (shiftEquiv n w x))=1 := by
  classical
  unfold canonicalDensity
  simp_rw [code_member_shift,and_self]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,code_member_card,nsmul_eq_mul]
  apply mul_inv_cancel₀
  rw [word_card]
  positivity

/-- Actual arbitrary-density-matrix upper bound at order 2^L. -/
theorem state_determination_upper (n : ℕ) (hn : 2≤n)
    (M : Matrix (Config n) (Config n) ℂ) (hM : M.PosSemidef)
    (htrace : ∑ x, M x x=1)
    (hm : SameMarginals n (2^n) M (canonicalDensity n)) :
    M=canonicalDensity n := by
  classical
  apply stabilizer_unique n M hM htrace
  · intro s t u hl
    have hk : 3≤2^n := by
      have h4 : 2^2≤2^n := Nat.pow_le_pow_right (by decide) hn
      omega
    rw [marginal_Z_check n M _ _ hk hm s t u]
    exact canonical_Z n s t u hl
  · intro i
    rw [marginal_X_check n _ M _ hm (codeBasis n i) (by rw [code_basis_weight])]
    exact canonical_X n (codeBasis n i)

/-- The fully dephased density is diagonal in the same computational basis. -/
noncomputable def diagonalDensity (n : ℕ) : Matrix (Config n) (Config n) ℂ := by
  classical
  exact fun x y => if x=y then canonicalDensity n x y else 0

theorem state_marginal_lower (n : ℕ) (k : ℕ) (hk : k<2^n) :
    SameMarginals n k (canonicalDensity n) (diagonalDensity n) := by
  classical
  intro S hS
  ext a b
  unfold reducedMatrix diagonalDensity
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : restrictConfig S x=a ∧ restrictConfig S y=b ∧ outsideEq S x y
  · rw [if_pos h,if_pos h]
    by_cases he : x=y
    · simp [he]
    · rw [if_neg he]
      unfold canonicalDensity
      apply if_neg
      rintro ⟨⟨w,hw⟩,⟨z,hz⟩⟩
      have ho : agreesOutside n S w z := by
        intro i hi
        rw [congrFun hw i,congrFun hz i]
        exact h.2.2 i hi
      have hh := outside_agreement_forces_equal n S (lt_of_le_of_lt hS hk) w z ho
      apply he
      rw [← hw,← hz,hh]
  · simp [h]

end Nightfall.GeometryBeforeCoherence
