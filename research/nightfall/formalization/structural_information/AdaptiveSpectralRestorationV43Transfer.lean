import AdaptiveSpectralRestorationV4Composition

/-! The actual convolution on the binary cube, Fourier transfer at the
degree of the loss, and capped transcript grafting. -/
set_option maxHeartbeats 14000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable local instance codeFintype (C : Submodule K (Word ι)) : Fintype C :=
  Fintype.ofFinite C

noncomputable def convolutionProxy (C : Submodule K (Word ι)) (p : Word ι → ℝ) (x : Word ι) : ℝ :=
  (∑ z : C,p (x+z.val))/(Fintype.card C:ℝ)

theorem code_card_pos (C : Submodule K (Word ι)) : (0:ℝ)<Fintype.card C := by
  exact_mod_cast (Fintype.card_pos (α := C))

theorem convolution_invariant (C : Submodule K (Word ι)) (p : Word ι → ℝ) :
    invariantMass C (convolutionProxy C p) := by
  intro z hz x
  let u : C := ⟨z,hz⟩
  let e : C ≃ C :=
    { toFun := fun v => u+v
      invFun := fun v => v-u
      left_inv := by intro v; change u+v-u=v; rw [add_comm u v,add_sub_cancel_right]
      right_inv := by intro v; change u+(v-u)=v; rw [add_comm u (v-u),sub_add_cancel] }
  have he := Equiv.sum_comp e (fun v : C => p (x+v.val))
  unfold convolutionProxy
  congr 1
  calc
    _ = ∑ v : C,p (x+(e v).val) := by
      apply Finset.sum_congr rfl
      intro v _
      change p (x+z+v.val)=p (x+(z+v.val))
      rw [add_assoc]
    _ = _ := he

theorem convolution_nonneg (C : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : ∀ x,0≤p x) (x : Word ι) : 0≤convolutionProxy C p x := by
  unfold convolutionProxy
  exact div_nonneg (Finset.sum_nonneg fun z _ => hp _) (code_card_pos C).le

theorem shifted_sum (p : Word ι → ℝ) (z : Word ι) :
    ∑ x,p (x+z) = ∑ x,p x := by
  let e : Word ι ≃ Word ι :=
    { toFun := fun x => x+z
      invFun := fun x => x-z
      left_inv := by intro x; exact add_sub_cancel_right x z
      right_inv := by intro x; exact sub_add_cancel x z }
  exact Equiv.sum_comp e p

theorem convolution_sum (C : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : ∑ x,p x=1) : ∑ x,convolutionProxy C p x=1 := by
  unfold convolutionProxy
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [shifted_sum, hp]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact mul_inv_cancel₀ (ne_of_gt (code_card_pos C))

noncomputable def charMoment (p : Word ι → ℝ) (w : Word ι) : ℝ :=
  ∑ x,p x*character w x

theorem shifted_moment (p : Word ι → ℝ) (w z : Word ι) :
    (∑ x,p (x+z)*character w x)=character w z*charMoment p w := by
  let e : Word ι ≃ Word ι :=
    { toFun := fun x => x+z
      invFun := fun x => x-z
      left_inv := by intro x; exact add_sub_cancel_right x z
      right_inv := by intro x; exact sub_add_cancel x z }
  have he := Equiv.sum_comp e (fun x => p x*character w x)
  change (∑ x,p (x+z)*character w (x+z))=charMoment p w at he
  have hh : (∑ x,p (x+z)*character w (x+z))=
      (∑ x,p (x+z)*character w x)*character w z := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [character_translate]
    ring
  rw [hh] at he
  by_cases hz : dot w z=0
  · have hsign : character w z=1 := by simp [character,signK,hz]
    rw [hsign,mul_one] at he
    simpa [hsign] using he
  · have hsign : character w z= -1 := by simp [character,signK,hz]
    rw [hsign] at he ⊢
    linarith

theorem convolution_moment (C : Submodule K (Word ι)) (p : Word ι → ℝ) (w : Word ι) :
    charMoment (convolutionProxy C p) w =
      if w ∈ annihilator C then charMoment p w else 0 := by
  classical
  by_cases hw : w∈annihilator C
  · rw [if_pos hw]
    unfold charMoment convolutionProxy
    have he : (∑ x, ((∑ z : C,p (x+z.val))/(Fintype.card C:ℝ))*character w x)=
        (∑ z : C,∑ x,p (x+z.val)*character w x)/(Fintype.card C:ℝ) := by
      rw [div_eq_mul_inv,Finset.sum_comm (s := (univ : Finset C))]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      simp only [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [he]
    have hz (z : C) : character w z.val=1 := by
      rw [character_commute]
      simp [character,signK,hw z.val z.property]
    simp_rw [shifted_moment,hz,one_mul]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp [ne_of_gt (code_card_pos C)] <;> rfl
  · rw [if_neg hw]
    have h : ¬ ∀ v ∈ C,dot v w=0 := hw
    push_neg at h
    obtain ⟨v,hv,hn⟩ := h
    have hsign : character w v= -1 := by
      rw [character_commute]
      simp [character,signK,hn]
    have hh := shifted_moment (convolutionProxy C p) w v
    simp_rw [convolution_invariant C p v hv] at hh
    change charMoment (convolutionProxy C p) w=character w v*charMoment (convolutionProxy C p) w at hh
    rw [hsign] at hh
    linarith

theorem functionCoeff_degree (f : Word ι → ℝ) (k : ℕ) (h : FourierDegreeLE f k) :
    degreeLE (functionCoeff f) k := by
  intro U hU
  unfold functionCoeff
  calc
    _ = uniformMass ι 0*(∑ x,f x*character (indicator U) x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      unfold uniformMass
      ring
    _ = 0 := by rw [h U hU,mul_zero]

theorem expectation_fourier (p f : Word ι → ℝ) :
    (∑ x,p x*f x)=∑ S : Finset ι,functionCoeff f S*charMoment p (indicator S) := by
  classical
  calc
    _ = ∑ x,p x*poly (functionCoeff f) x := by
      simp only [functionCoeff_eval]
    _ = _ := by
      unfold poly charMoment
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- Eq. (19), on the actual convolution proxy and actual Fourier coefficients. -/
theorem convolution_loss_transfer (C : Submodule K (Word ι)) (p f : Word ι → ℝ)
    (k : ℕ) (hdeg : FourierDegreeLE f k) (tau : ℝ)
    (hrisk : ∑ x,convolutionProxy C p x*f x≤tau) :
    (∑ x,p x*f x) ≤ tau+
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => indicator S∉annihilator C ∧ S.card≤k),
        |functionCoeff f S| * |charMoment p (indicator S)| := by
  classical
  have hd := functionCoeff_degree f k hdeg
  have he : (∑ x,p x*f x)-(∑ x,convolutionProxy C p x*f x)=
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => indicator S∉annihilator C ∧ S.card≤k),
        functionCoeff f S*charMoment p (indicator S) := by
    rw [expectation_fourier p f,expectation_fourier (convolutionProxy C p) f,← Finset.sum_sub_distrib,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    rw [convolution_moment]
    by_cases hm : indicator S∈annihilator C
    · simp [hm]
    · by_cases hs : S.card≤k
      · simp [hm,hs]
      · simp [hm,hs,hd S (lt_of_not_ge hs)]
  have hb : (∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => indicator S∉annihilator C ∧ S.card≤k),
      functionCoeff f S*charMoment p (indicator S)) ≤
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => indicator S∉annihilator C ∧ S.card≤k),
        |functionCoeff f S| * |charMoment p (indicator S)| := by
    apply Finset.sum_le_sum
    intro S _
    simpa [abs_mul] using le_abs_self (functionCoeff f S*charMoment p (indicator S))
  linarith

theorem actual_loss_convolution (C : Submodule K (Word ι)) (p : Word ι → ℝ)
    (a : Coeff ι) (d : ℕ) (hd : degreeLE a d)
    (T : QueryTree ι) (Q : ℕ) (hQ : ∀ x,T.queries x≤Q) (tau : ℝ)
    (hrisk : ∑ x,convolutionProxy C p x*(poly a x-T.eval x)^2≤tau) :
    let f := fun x => (poly a x-T.eval x)^2
    let k := min (Fintype.card ι) (max (2*d) (d+Q))
    (∑ x,p x*f x) ≤ tau+
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => indicator S∉annihilator C ∧ S.card≤k),
        |functionCoeff f S| * |charMoment p (indicator S)| := by
  dsimp only
  apply convolution_loss_transfer
  · intro U hu
    have hc : U.card≤Fintype.card ι := Finset.card_le_univ U
    exact tree_loss_degree a d hd T Q hQ U (by omega)
  · exact hrisk

/-- Full observation fallback caps the posterior graft at the ambient dimension
without worsening any nonnegative conditional-risk certificate. -/
theorem posterior_graft_capped (P : QueryTree ι) (subtree : ℝ → QueryTree ι)
    (a : Coeff ι) (hb : ∀ x,0≤poly a x ∧ poly a x≤1)
    (h q : ℕ) (hP : ∀ x,P.queries x≤h)
    (hsub : ∀ x,(subtree (P.eval x)).queries x≤q ∧
      0≤(subtree (P.eval x)).eval x ∧ (subtree (P.eval x)).eval x≤1) :
    ∃ T : QueryTree ι,
      (∀ x,T.queries x ≤ min (Fintype.card ι) (h+q) ∧ 0≤T.eval x ∧ T.eval x≤1) ∧
      ∀ (p : Word ι → ℝ) (tau : ℝ → ℝ), (∀ x,0≤p x) →
        (∀ v ∈ (univ : Finset (Word ι)).image P.eval,
          (∑ x,if P.eval x=v then p x*(poly a x-(subtree v).eval x)^2 else 0) ≤
          tau v*(∑ x,if P.eval x=v then p x else 0)) →
        (∑ x,p x*(poly a x-T.eval x)^2)≤
        ∑ v ∈ (univ : Finset (Word ι)).image P.eval,tau v*(∑ x,if P.eval x=v then p x else 0) := by
  classical
  by_cases hc : h+q≤Fintype.card ι
  · refine ⟨graftTree subtree P,?_,?_⟩
    · intro x
      rw [min_eq_right hc,graft_queries,graft_eval]
      exact ⟨Nat.add_le_add (hP x) (hsub x).1,(hsub x).2⟩
    · intro p tau _ hlocal
      exact (posterior_graft_error P subtree a h q p tau hP hsub hlocal).2
  · refine ⟨fullReadTree a,?_,?_⟩
    · intro x
      rw [min_eq_left (by omega),(fullReadTree_spec a x).1,(fullReadTree_spec a x).2]
      exact ⟨le_refl _,hb x⟩
    · intro p tau hp hlocal
      have hr := (posterior_graft_error P subtree a h q p tau hP hsub hlocal).2
      have hnon : 0 ≤ ∑ x,p x*(poly a x-(graftTree subtree P).eval x)^2 :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
      have hz : (∑ x,p x*(poly a x-(fullReadTree a).eval x)^2)=0 := by
        simp only [fun x => (fullReadTree_spec a x).2,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,Finset.sum_const_zero]
      rw [hz]
      exact hnon.trans hr

set_option pp.fullNames true
#print axioms convolution_invariant
#print axioms convolution_nonneg
#print axioms convolution_sum
#print axioms convolution_moment
#print axioms convolution_loss_transfer
#print axioms actual_loss_convolution
#print axioms posterior_graft_capped
end Nightfall.AdaptiveSpectralRestoration
