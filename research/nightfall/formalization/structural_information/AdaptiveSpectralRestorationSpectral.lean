import AdaptiveSpectralRestorationMoments
import AdaptiveSpectralRestorationCore

/-! The actual finite spectral Gram estimate at a clean queried cylinder.
The coefficient set is finite, with degree and unread support constraints. -/
set_option maxHeartbeats 5000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem clean_fiber_card (D : Submodule K (Word ι)) (A : Finset ι)
    (d m : ℕ) (hc : Clean D A d m)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F, S.card ≤ d ∧ Disjoint A S)
    (S0 : Finset ι) (h0 : S0 ∈ F) :
    ((F.filter (fun S => indicator S-indicator S0 ∈ residual D A))).card ≤ m := by
  classical
  let G := F.filter (fun S => indicator S-indicator S0 ∈ residual D A)
  have hG0 : S0 ∈ G := by simp [G,h0]
  by_contra hn
  have hm : m ≤ (G.erase S0).card := by
    rw [Finset.card_erase_of_mem hG0]
    change ¬ G.card ≤ m at hn
    omega
  obtain ⟨H,hH,hcard⟩ := Finset.exists_subset_card_eq hm
  let e := Finset.equivFinOfCardEq hcard
  let S : Fin m → Finset ι := fun j => (e.symm j).1
  have hmem (j : Fin m) : S j ∈ G.erase S0 := hH (e.symm j).2
  have hmemG (j : Fin m) : S j ∈ G := Finset.mem_of_mem_erase (hmem j)
  have hh (j : Fin m) : S j ∈ F ∧ indicator (S j)-indicator S0 ∈ residual D A :=
    Finset.mem_filter.mp (hmemG j)
  have hinj : Function.Injective S := by
    intro j k h
    exact e.symm.injective (Subtype.ext h)
  exact hc.2 ⟨S0,S,(hF S0 h0).1,fun j => (hF _ (hh j).1).1,
    fun j => (hF _ (hh j).1).2,fun j => Finset.ne_of_mem_erase (hmem j),
    hinj,fun j => (hh j).2⟩

theorem neg_word (w : Word ι) : -w=w := by
  ext i
  change -(w i)=w i
  have h : ∀ a : K, -a=a := by decide
  exact h (w i)

theorem character_mul (w v x : Word ι) :
    character w x*character v x = character (w-v) x := by
  simp only [sub_eq_add_neg,neg_word,character,dot_add_left,signK_add]

theorem abs_character (w x : Word ι) : |character w x|=1 := by
  unfold character signK
  split_ifs <;> norm_num

noncomputable def gram (p : Word ι → ℝ) (w v : Word ι) : ℝ :=
  ∑ x, p x*character w x*character v x

theorem gram_abs (p : Word ι → ℝ) (hp : ∀ x, 0 ≤ p x) (w v : Word ι) :
    |gram p w v| ≤ ∑ x,p x := by
  unfold gram
  calc
    _ ≤ ∑ x, |p x*character w x*character v x| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp [abs_mul,abs_character,abs_of_nonneg (hp x)]

theorem indicator_unread (A S : Finset ι) (h : Disjoint A S) :
    ∀ i ∈ A, indicator S i=0 := by
  intro i hi
  have hn : i ∉ S := fun hs => Finset.disjoint_left.mp h hi hs
  simp [indicator,hn]

theorem cylinder_gram_zero (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : invariantMass (annihilator D) p) (A : Finset ι) (h : Word ι)
    (S T : Finset ι) (hS : Disjoint A S) (hT : Disjoint A T)
    (hn : indicator S-indicator T ∉ residual D A) :
    gram (cylinderMass p A h) (indicator S) (indicator T) = 0 := by
  unfold gram
  have he : (∑ x, cylinderMass p A h x*character (indicator S) x*character (indicator T) x) =
      ∑ x,cylinderMass p A h x*character (indicator S-indicator T) x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_assoc,character_mul]
  rw [he]
  apply cylinder_character_zero D p hp A h _ _ hn
  intro i hi
  change indicator S i-indicator T i=0
  rw [indicator_unread A S hS i hi,indicator_unread A T hT i hi,sub_zero]

/-- A symmetric finite matrix with at most m nonzero entries per row
and entries bounded in magnitude by mass has quadratic-form cap m*mass.
This is the row-sum proof of the same spectral fiber inequality. -/
theorem gram_row_cap {J : Type*} [DecidableEq J]
    (F : Finset J) (R : J → J → Prop) [DecidableRel R]
    (a : J → ℝ) (G : J → J → ℝ) (mass : ℝ) (m : ℕ)
    (hmass : 0 ≤ mass)
    (hsym : ∀ i j, R i j ↔ R j i)
    (hcard : ∀ i ∈ F, (F.filter (R i)).card ≤ m)
    (habs : ∀ i ∈ F, ∀ j ∈ F, |G i j| ≤ mass)
    (hzero : ∀ i ∈ F, ∀ j ∈ F, ¬ R i j → G i j=0) :
    (∑ i ∈ F, ∑ j ∈ F,a i*a j*G i j) ≤ mass*(m:ℝ)*(∑ i ∈ F,(a i)^2) := by
  classical
  have hterm (i j : J) (hi : i ∈ F) (hj : j ∈ F) :
      a i*a j*G i j ≤ if R i j then mass*((a i)^2+(a j)^2)/2 else 0 := by
    by_cases h : R i j
    · rw [if_pos h]
      have h1 : |a i| * |a j| ≤ ((a i)^2+(a j)^2)/2 := by
        nlinarith [sq_nonneg (|a i|-|a j|),sq_abs (a i),sq_abs (a j)]
      calc
        _ ≤ |a i*a j*G i j| := le_abs_self _
        _ = |a i| * |a j| * |G i j| := by rw [abs_mul,abs_mul]
        _ ≤ |a i| * |a j| * mass := mul_le_mul_of_nonneg_left (habs i hi j hj) (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h1 hmass]
    · rw [if_neg h,hzero i hi j hj h,mul_zero]
  have hsum := Finset.sum_le_sum (fun i hi =>
    Finset.sum_le_sum (fun j hj => hterm i j hi hj))
  have hrow (i : J) (hi : i ∈ F) :
      (∑ j ∈ F,if R i j then (a i)^2 else 0) ≤ (m:ℝ)*(a i)^2 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i hi) (sq_nonneg _)
  have hA : (∑ i ∈ F,∑ j ∈ F,if R i j then (a i)^2 else 0)
      ≤ (m:ℝ)*(∑ i ∈ F,(a i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hrow
  have hB : (∑ i ∈ F,∑ j ∈ F,if R i j then (a j)^2 else 0) =
      ∑ i ∈ F,∑ j ∈ F,if R i j then (a i)^2 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : R i j
      · simp [hij, (hsym i j).mp hij]
      · have hji : ¬ R j i := fun h => hij ((hsym j i).mp h)
        simp [hij, hji]
  have heq : (∑ i ∈ F,∑ j ∈ F,if R i j then mass*((a i)^2+(a j)^2)/2 else 0) =
      mass/2*((∑ i ∈ F,∑ j ∈ F,if R i j then (a i)^2 else 0)+
        (∑ i ∈ F,∑ j ∈ F,if R i j then (a j)^2 else 0)) := by
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : R i j <;> simp [h] <;> ring
  rw [heq,hB] at hsum
  have h := mul_le_mul_of_nonneg_left hA hmass
  nlinarith

/-- Actual clean-cylinder squared Fourier loss. Here F is the set of
nonconstant frequencies of the restricted polynomial, and a their
coefficients. The bound holds for any invariant mass, including mixtures. -/
theorem cylinder_spectral_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (d m : ℕ) (hc : Clean D A d m)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F, S.card ≤ d ∧ Disjoint A S)
    (a : Finset ι → ℝ) :
    (∑ x, cylinderMass p A h x*(∑ S ∈ F,a S*character (indicator S) x)^2)
      ≤ (∑ x,cylinderMass p A h x)*(m:ℝ)*(∑ S ∈ F,(a S)^2) := by
  classical
  let p' := cylinderMass p A h
  have hp' : ∀ x, 0 ≤ p' x := by
    intro x
    unfold p' cylinderMass
    split_ifs <;> simp [hp0 x]
  let R : Finset ι → Finset ι → Prop := fun S T => indicator T-indicator S ∈ residual D A
  let G : Finset ι → Finset ι → ℝ := fun S T => gram p' (indicator S) (indicator T)
  have hsym (S T : Finset ι) : R S T ↔ R T S := by
    change indicator T-indicator S ∈ residual D A ↔ indicator S-indicator T ∈ residual D A
    constructor <;> intro hh
    · have he := (residual D A).neg_mem hh
      simpa [neg_sub] using he
    · have he := (residual D A).neg_mem hh
      simpa [neg_sub] using he
  have hcard : ∀ S ∈ F,(F.filter (R S)).card ≤ m :=
    fun S hS => clean_fiber_card D A d m hc F hF S hS
  have hzero (S : Finset ι) (hS : S ∈ F) (T : Finset ι) (hT : T ∈ F) (hn : ¬R S T) :
      G S T = 0 := by
    exact cylinder_gram_zero D p hp A h S T (hF S hS).2 (hF T hT).2
      (fun he => hn ((hsym T S).mp he))
  have hb := gram_row_cap F R a G (∑ x,p' x) m
    (Finset.sum_nonneg fun x _ => hp' x) hsym hcard
    (fun S _ T _ => gram_abs p' hp' (indicator S) (indicator T)) hzero
  have heq : (∑ x,p' x*(∑ S ∈ F,a S*character (indicator S) x)^2) =
      ∑ S ∈ F,∑ T ∈ F,a S*a T*G S T := by
    calc
      _ = ∑ x,∑ S ∈ F,∑ T ∈ F,
          a S*a T*(p' x*character (indicator S) x*character (indicator T) x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_two,Finset.sum_mul,Finset.mul_sum]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        apply Finset.sum_congr rfl
        intro T _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro T _
        simp [G,gram,Finset.mul_sum]
  exact heq.le.trans hb

#print axioms clean_fiber_card
#print axioms character_mul
#print axioms gram_abs
#print axioms cylinder_gram_zero
#print axioms gram_row_cap
#print axioms cylinder_spectral_loss

theorem gram_expand (p : Word ι → ℝ) (F : Finset (Finset ι))
    (a : Finset ι → ℝ) :
    (∑ x,p x*(∑ S ∈ F,a S*character (indicator S) x)^2) =
      ∑ S ∈ F,∑ T ∈ F,a S*a T*gram p (indicator S) (indicator T) := by
  classical
  calc
    _ = ∑ x,∑ S ∈ F,∑ T ∈ F,
        a S*a T*(p x*character (indicator S) x*character (indicator T) x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_two,Finset.sum_mul,Finset.mul_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      simp [gram,Finset.mul_sum]

theorem gram_diag (p : Word ι → ℝ) (w : Word ι) :
    gram p w w = ∑ x,p x := by
  unfold gram
  apply Finset.sum_congr rfl
  intro x _
  have h : character w x * character w x = 1 := by
    rw [← pow_two,character,signK_sq]
  rw [mul_assoc,h,mul_one]

theorem gram_orthogonal_energy (p : Word ι → ℝ) (F : Finset (Finset ι))
    (a : Finset ι → ℝ)
    (hz : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → gram p (indicator S) (indicator T)=0) :
    (∑ x,p x*(∑ S ∈ F,a S*character (indicator S) x)^2) =
      (∑ x,p x)*(∑ S ∈ F,(a S)^2) := by
  classical
  rw [gram_expand,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.sum_eq_single S]
  · rw [gram_diag]
    ring
  · intro T hT hn
    rw [hz S hS T hT (Ne.symm hn),mul_zero]
  · exact fun hn => False.elim (hn hS)

#print axioms gram_expand
#print axioms gram_orthogonal_energy

end Nightfall.AdaptiveSpectralRestoration
