import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV21
open Finset
set_option maxHeartbeats 15000000

abbrev Cube (I : Type*) := I → Bool
def sg (b : Bool) : ℝ := if b then 1 else -1
noncomputable def chi {I : Type*} (S : Finset I) (x : Cube I) : ℝ :=
  ∏ i ∈ S, sg (x i)

def HasDegree {I : Type*} [Fintype I] (f : Cube I → ℝ) (d : ℕ) : Prop :=
  ∃ c : Finset I → ℝ, (∀ S, d < S.card → c S = 0) ∧
    ∀ x, f x = ∑ S, c S * chi S x

-- Degree algebra adapted from the existing AaronsonAmbainis.Bridge.Algebra
-- and Fourier proof chain; here true represents +1.
theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

theorem chi_univ {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (x : Cube I) :
    chi S x = ∏ i, if i ∈ S then sg (x i) else 1 := by
  unfold chi
  rw [Fintype.prod_ite_mem]

theorem chi_mul {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Finset I) (x : Cube I) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  rw [chi_univ S,chi_univ T,chi_univ (symmDiff S T),← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [Finset.mem_symmDiff,hs,ht,sg_sq]

theorem degree_mono {I : Type*} [Fintype I] {f : Cube I → ℝ} {d e : ℕ}
    (h : HasDegree f d) (hde : d ≤ e) : HasDegree f e := by
  obtain ⟨c,hc,hf⟩ := h
  exact ⟨c,fun S hs => hc S (lt_of_le_of_lt hde hs),hf⟩

theorem degree_chi {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) :
    HasDegree (chi S) S.card := by
  classical
  refine ⟨fun T => if T = S then 1 else 0, ?_, ?_⟩
  · intro T hT
    have hn : T ≠ S := by intro he; subst T; omega
    simp [hn]
  · intro x
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hn
      simp [hn]
    · simp

theorem degree_const {I : Type*} [Fintype I] [DecidableEq I] (a : ℝ) (d : ℕ) :
    HasDegree (fun _ : Cube I => a) d := by
  classical
  refine ⟨fun S => if S = ∅ then a else 0, ?_, ?_⟩
  · intro S hS
    have hn : S ≠ ∅ := by intro he; subst S; simp at hS
    simp [hn]
  · intro x
    rw [Finset.sum_eq_single (∅ : Finset I)]
    · simp [chi]
    · intro S _ hn
      simp [hn]
    · simp

theorem degree_add {I : Type*} [Fintype I] {f g : Cube I → ℝ} {d : ℕ}
    (hf : HasDegree f d) (hg : HasDegree g d) :
    HasDegree (fun x => f x+g x) d := by
  obtain ⟨a,ha,hfa⟩ := hf
  obtain ⟨b,hb,hgb⟩ := hg
  refine ⟨fun S => a S+b S,fun S hs => by simp [ha S hs,hb S hs],fun x => ?_⟩
  simp only [add_mul,Finset.sum_add_distrib]
  rw [← hfa x,← hgb x]

theorem degree_scale {I : Type*} [Fintype I] (r : ℝ) {f : Cube I → ℝ} {d : ℕ}
    (hf : HasDegree f d) : HasDegree (fun x => r*f x) d := by
  obtain ⟨a,ha,hfa⟩ := hf
  refine ⟨fun S => r*a S,fun S hs => by simp [ha S hs],fun x => ?_⟩
  change r*f x = ∑ S, (r*a S)*chi S x
  rw [hfa x,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem degree_sum {I A : Type*} [Fintype I] [DecidableEq I]
    (s : Finset A) {F : A → Cube I → ℝ} {d : ℕ}
    (h : ∀ a ∈ s, HasDegree (F a) d) :
    HasDegree (fun x => ∑ a ∈ s,F a x) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_const (I := I) 0 d
  | insert a s ha ih =>
    have h1 := degree_add (h a (Finset.mem_insert_self a s))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))
    have he : (fun x => ∑ b ∈ insert a s,F b x) = fun x => F a x + ∑ b ∈ s,F b x := by
      funext x
      rw [Finset.sum_insert ha]
    rw [he]
    exact h1

theorem degree_mul {I : Type*} [Fintype I] [DecidableEq I]
    {f g : Cube I → ℝ} {d e : ℕ} (hf : HasDegree f d) (hg : HasDegree g e) :
    HasDegree (fun x => f x*g x) (d+e) := by
  obtain ⟨a,ha,hfa⟩ := hf
  obtain ⟨b,hb,hgb⟩ := hg
  have he : (fun x => f x*g x) =
      fun x => ∑ S : Finset I,∑ T : Finset I,(a S*b T)*chi (symmDiff S T) x := by
    funext x
    rw [hfa x,hgb x,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro T _
    rw [← chi_mul]
    ring
  rw [he]
  refine degree_sum _ (fun S _ => degree_sum _ (fun T _ => ?_))
  by_cases hs : d < S.card
  · have hz : (fun x => a S*b T*chi (symmDiff S T) x) = fun _ => 0 := by
      funext x
      simp [ha S hs]
    rw [hz]
    exact degree_const 0 _
  · by_cases ht : e < T.card
    · have hz : (fun x => a S*b T*chi (symmDiff S T) x) = fun _ => 0 := by
        funext x
        simp [hb T ht]
      rw [hz]
      exact degree_const 0 _
    · apply degree_scale
      apply degree_mono (degree_chi _)
      have hsub : symmDiff S T ⊆ S ∪ T := by
        intro i hi
        rw [Finset.mem_symmDiff] at hi
        rcases hi with ⟨h,_⟩ | ⟨h,_⟩
        · exact Finset.mem_union.mpr (Or.inl h)
        · exact Finset.mem_union.mpr (Or.inr h)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S T).trans
        (Nat.add_le_add (not_lt.mp hs) (not_lt.mp ht)))

noncomputable def clip (x : ℝ) : ℝ := min 1 (max 0 x)
theorem clip_range (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := by
  unfold clip
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem clip_loss_le (p g : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    (p-clip g)^2 ≤ (p-g)^2 := by
  unfold clip
  rcases le_total g 0 with hg | hg
  · rw [max_eq_left hg,min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    nlinarith [sq_nonneg g,mul_nonpos_of_nonneg_of_nonpos hp.1 hg]
  · rw [max_eq_right hg]
    rcases le_total g 1 with h | h
    · rw [min_eq_right h]
    · rw [min_eq_left h]
      nlinarith [sq_nonneg (g-1),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp.2)]

noncomputable def risk {X : Type*} [Fintype X] (mu P G : X → ℝ) : ℝ :=
  ∑ x,mu x*(P x-G x)^2

noncomputable def tv {X : Type*} [Fintype X] (mu nu : X → ℝ) : ℝ :=
  (∑ x,|nu x-mu x|)/2

theorem positive_part_sum {X : Type*} [Fintype X] (mu nu : X → ℝ)
    (hmu : ∑ x,mu x=1) (hnu : ∑ x,nu x=1) :
    (∑ x,max (nu x-mu x) 0) = tv mu nu := by
  have h : ∀ x : X, 2*max (nu x-mu x) 0 = |nu x-mu x|+(nu x-mu x) := by
    intro x
    by_cases hx : 0 ≤ nu x-mu x
    · rw [max_eq_left hx,abs_of_nonneg hx]
      ring
    · have hx' := le_of_lt (lt_of_not_ge hx)
      rw [max_eq_right hx',abs_of_nonpos hx']
      ring
  have he : 2*(∑ x,max (nu x-mu x) 0) = ∑ x,|nu x-mu x| := by
    rw [Finset.mul_sum]
    simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,hnu,hmu,sub_self,add_zero]
  unfold tv
  linarith

theorem polynomial_loss_transfer {I : Type*} [Fintype I] [DecidableEq I]
    (mu nu P G : Cube I → ℝ) (d : ℕ) (W r D D0 : ℝ)
    (hmu : ∀ x,0 ≤ mu x) (hnu : ∀ x,0 ≤ nu x)
    (hmass : ∑ x,mu x=1) (hnmass : ∑ x,nu x=1)
    (hP : ∀ x,0 ≤ P x ∧ P x ≤ 1) (hW : 0 ≤ W) (hG : ∀ x,|G x| ≤ W)
    (hp : HasDegree P d) (hg : HasDegree G d) (hr : risk mu P G ≤ r)
    (hdisc : ∀ f : Cube I → ℝ, HasDegree f (2*d) →
      (∀ x,0 ≤ f x ∧ f x ≤ 1) →
      |(∑ x,nu x*f x)-(∑ x,mu x*f x)| ≤ D) :
    risk nu P (fun x => clip (G x)) ≤ r+(1+W)^2*D ∧
    risk nu P (fun x => clip (G x)) ≤ r+tv mu nu ∧
    (0 ≤ D0 → (∀ x,nu x ≤ D0*mu x) →
      risk nu P (fun x => clip (G x)) ≤ D0*r) := by
  classical
  have hden : 0 < (1+W)^2 := by positivity
  have hdiff : HasDegree (fun x => P x-G x) d := by
    have h := degree_add hp (degree_scale (-1) hg)
    have he : (fun x => P x + -1*G x) = fun x => P x-G x := by funext x; ring
    rw [he] at h
    exact h
  let test : Cube I → ℝ := fun x => (P x-G x)^2/(1+W)^2
  have hdeg : HasDegree test (2*d) := by
    have hh := degree_scale ((1+W)^2)⁻¹ (degree_mul hdiff hdiff)
    have he : (fun x => ((1+W)^2)⁻¹*((P x-G x)*(P x-G x))) = test := by
      funext x
      unfold test
      rw [div_eq_mul_inv,pow_two]
      ring
    rw [he] at hh
    simpa [two_mul] using hh
  have htest (x : Cube I) : 0 ≤ test x ∧ test x ≤ 1 := by
    unfold test
    have hp' : |P x| ≤ 1 := by simpa [abs_of_nonneg (hP x).1] using (hP x).2
    have hab : |P x-G x| ≤ 1+W := by
      calc
        _ ≤ |P x|+|G x| := by simpa using abs_sub_le (P x) 0 (G x)
        _ ≤ _ := add_le_add hp' (hG x)
    refine ⟨div_nonneg (sq_nonneg _) hden.le,?_⟩
    apply (div_le_iff₀ hden).2
    rw [one_mul]
    nlinarith [sq_abs (P x-G x),mul_le_mul hab hab (abs_nonneg _) (by linarith : 0 ≤ 1+W)]
  have htransfer := (abs_le.mp (hdisc test hdeg htest)).2
  have hscale (w : Cube I → ℝ) :
      (∑ x,w x*test x) = risk w P G/(1+W)^2 := by
    unfold test risk
    simp only [mul_div_assoc,Finset.sum_div]
  rw [hscale nu,hscale mu,← sub_div] at htransfer
  have hraw : risk nu P G ≤ r+(1+W)^2*D := by
    have ht := (div_le_iff₀ hden).mp htransfer
    linarith only [ht,hr,show D*(1+W)^2=(1+W)^2*D by ring]
  let F : Cube I → ℝ := fun x => clip (G x)
  have hclip (w : Cube I → ℝ) (hw : ∀ x,0 ≤ w x) : risk w P F ≤ risk w P G := by
    unfold risk
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (clip_loss_le _ _ (hP x)) (hw x)
  have hmuc : risk mu P F ≤ r := (hclip mu hmu).trans hr
  have hbounded (x : Cube I) : 0 ≤ (P x-F x)^2 ∧ (P x-F x)^2 ≤ 1 := by
    have hc := clip_range (G x)
    have hf : 0 ≤ F x ∧ F x ≤ 1 := hc
    have ha : |P x-F x| ≤ 1 := abs_le.mpr ⟨by linarith [(hP x).1,hf.2],by linarith [(hP x).2,hf.1]⟩
    exact ⟨sq_nonneg _,by nlinarith [sq_abs (P x-F x),mul_le_mul ha ha (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]⟩
  refine ⟨(hclip nu hnu).trans hraw,?_,?_⟩
  · have he : risk nu P F-risk mu P F =
        ∑ x,(nu x-mu x)*(P x-F x)^2 := by
      unfold risk
      simp only [sub_mul,Finset.sum_sub_distrib]
    have htv : risk nu P F-risk mu P F ≤ tv mu nu := by
      rw [he,← positive_part_sum mu nu hmass hnmass]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : 0 ≤ nu x-mu x
      · rw [max_eq_left hx]
        nlinarith [mul_le_mul_of_nonneg_left (hbounded x).2 hx]
      · rw [max_eq_right (le_of_lt (lt_of_not_ge hx))]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hx)) (hbounded x).1
    linarith
  · intro hD0 hdom
    calc
      risk nu P F ≤ ∑ x,(D0*mu x)*(P x-F x)^2 := by
        unfold risk
        exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hdom x) (sq_nonneg _))
      _ = D0*risk mu P F := by
        unfold risk
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ D0*r := mul_le_mul_of_nonneg_left hmuc hD0

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.polynomial_loss_transfer
