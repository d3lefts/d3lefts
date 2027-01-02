# Actual log-log window occurrence excess: fixed compact probe, native Dedekind zeta
Native Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and GLN 9924a353b78b2920c20fdf585ae0e302d6206451. All 20 named endpoints in this batch independently kernel-replayed, final NativeLoglogTheorem replay exit zero (320 cumulative). The actual theorem native_loglog_excess_from_menu proves excess multiplicity proportional to log log U inside radius proportional to log log U, for actual native completed Dedekind functions of equal degree when the finite prime contrast menu exists. Such a menu follows from a differing unramified prime-power coefficient (native_power_big_menu). Coinciding complex zeros are subtracted before taking positive excess. No RH assumption. The arbitrary unequal-zeta premise bridge and general Artin/automorphic results are not yet end-to-end certified. Source attribution: generic contour input latticedefect/unified-field-lean 682fce3d91954471fd53fe5ed27e881efff7a4ec (not redistributed).

## DyadicFiniteSum
```lean
import WindowTails
noncomputable section
open Set Filter
open scoped BigOperators
namespace Nightfall.V21.Native

theorem nat_add_one_le_two_pow (j:ℕ) : (j:ℝ)+1≤(2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    push_cast
    have hj : (0:ℝ)≤j := by positivity
    linarith

/-- Every point beyond H lies in a numbered dyadic shell. -/
theorem dyadic_shell_exists (H r:ℝ) (hH:0<H) (hr:H≤r) :
    ∃ j:ℕ, (2:ℝ)^j*H≤r ∧ r<(2:ℝ)^(j+1)*H := by
  have hx : ∃ j:ℕ,r<(2:ℝ)^(j+1)*H := by
    obtain ⟨j,hj⟩ := exists_nat_gt (r/H)
    refine ⟨j,?_⟩
    have h1 := (div_lt_iff₀ hH).mp hj
    have h2 : (j:ℝ)≤(2:ℝ)^(j+1) := by
      have h := nat_add_one_le_two_pow (j+1)
      push_cast at h
      linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_right h2 hH.le)
  let j := Nat.find hx
  refine ⟨j,?_,Nat.find_spec hx⟩
  cases hj:j with
  | zero => simpa using hr
  | succ k =>
    have hlt:k<Nat.find hx := by change k<j; omega
    have hh := Nat.find_min hx hlt
    exact le_of_not_gt (by simpa [hj] using hh)

/-- Summing the measured dyadic envelope over any finite set loses no
    extra logarithmic factor. This is the combinatorial summation, with
    the physical count measured by a nonnegative weight. -/
theorem dyadic_finite_sum {α:Type*} (S:Finset α) (r m F:α→ℝ) (H V C L B:ℝ)
    (hH:0<H) (hV:0≤V) (hC:0≤C) (hL:0≤L) (hB:0≤B)
    (hm:∀ z∈S,0≤m z) (hr:∀ z∈S,H≤r z)
    (hF:∀ z∈S,∀ j:ℕ,(2:ℝ)^j*H≤r z→F z≤B*(1/16:ℝ)^j)
    (hcount:∀ j:ℕ, ∀ T:Finset α, T⊆S →
      (∀ z∈T,r z<(2:ℝ)^(j+1)*H) →
      ∑ z∈T,m z ≤ C*V*(2:ℝ)^j*(L+((j:ℝ)+1)*Real.log 2)) :
    ∑ z∈S,m z*F z ≤ C*V*B*(L*(8/7)+(64/49)*Real.log 2) := by
  classical
  let j : α→ℕ := fun z => if hz:z∈S then Classical.choose (dyadic_shell_exists H (r z) hH (hr z hz)) else 0
  have hj (z:α) (hz:z∈S) : (2:ℝ)^j z*H≤r z ∧ r z<(2:ℝ)^(j z+1)*H := by
    simp only [j,dif_pos hz]
    exact Classical.choose_spec (dyadic_shell_exists H (r z) hH (hr z hz))
  let J := S.image j
  let T (i:ℕ) := S.filter (fun z=>j z=i)
  let mass (i:ℕ) := C*V*B*(L*(1/8:ℝ)^i+((i:ℝ)+1)*(1/8:ℝ)^i*Real.log 2)
  have hmass0 i : 0≤mass i := by dsimp [mass]; positivity
  have hmajor := dyadic_shell_tail_bound mass (C*V*B) L (1/8)
    (by positivity) hL (by norm_num) (by norm_num) hmass0 (fun i=>le_rfl)
  have hterm (i:ℕ) : ∑ z∈T i,m z*F z ≤ mass i := by
    have hsub : T i⊆S := Finset.filter_subset _ _
    have hi (z:α) (hz:z∈T i) : j z=i := (Finset.mem_filter.mp hz).2
    have hf (z:α) (hz:z∈T i) : F z≤B*(1/16:ℝ)^i := by
      have hh := (hj z (hsub hz)).1
      rw [hi z hz] at hh
      exact hF z (hsub hz) i hh
    have hcnt := hcount i (T i) hsub (fun z hz=>by
      have hh := (hj z (hsub hz)).2
      rwa [hi z hz] at hh)
    calc
      _ ≤ ∑ z∈T i,m z*(B*(1/16:ℝ)^i) :=
        Finset.sum_le_sum (fun z hz=>mul_le_mul_of_nonneg_left (hf z hz) (hm z (hsub hz)))
      _ = (∑ z∈T i,m z)*(B*(1/16:ℝ)^i) := by rw [Finset.sum_mul]
      _ ≤ (C*V*(2:ℝ)^i*(L+((i:ℝ)+1)*Real.log 2))*(B*(1/16:ℝ)^i) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = mass i := by
        dsimp [mass]
        have hp : (2:ℝ)^i*(1/16:ℝ)^i=(1/8:ℝ)^i := by rw [← mul_pow]; norm_num
        rw [show (C*V*(2:ℝ)^i*(L+((i:ℝ)+1)*Real.log 2))*(B*(1/16:ℝ)^i)=
            C*V*B*((2:ℝ)^i*(1/16:ℝ)^i)*(L+((i:ℝ)+1)*Real.log 2) by ring,hp]
        ring
  have hmap : ∀ z∈S,j z∈J := fun z hz=>Finset.mem_image_of_mem j hz
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun z=>m z*F z)]
  calc
    _ ≤ ∑ i∈J,mass i := Finset.sum_le_sum (fun i _=>hterm i)
    _ ≤ ∑' i,mass i := Summable.sum_le_tsum J (fun i _=>hmass0 i) hmajor.1
    _ ≤ _ := hmajor.2

#print axioms nat_add_one_le_two_pow
#print axioms dyadic_shell_exists
#print axioms dyadic_finite_sum
end Nightfall.V21.Native

```
## DyadicPointTail
```lean
import ExactProbeTail
import DyadicFiniteSum

noncomputable section
open ComplexConjugate
namespace Nightfall.V21.Native

/-- The compact prime probe has dyadically summable strip tails, with
    both the convolution-order and exponential-barrier prefactors explicit. -/
theorem exactProbe_dyadic_tail (P : Finset Nat.Primes) (θ:P→ℝ) (f:ℝ→ℂ)
    (hf:Continuous f) (hc:HasCompactSupport f) (hs:∀ t,f (-t)=conj (f t))
    (V C D:ℝ) (n:ℕ) (hn:1≤n) (hV:4≤V) (hC:0≤C) (hD:0≤D)
    (hCV:4*C*(n+1:ℕ)≤V)
    (hglobal:∀ w:ℂ, |w.re|≤1/2 → (stripTransform (exactMenuProbe P θ f V) w).re≤D)
    (hdec:∀ u:ℝ, u≠0 → ‖stripTransform f ((u:ℂ)*Complex.I)‖≤
      (C*(n+1:ℕ)/|u|)^(2*(n+1)))
    (j:ℕ) (w:ℂ) (hw:|w.re|≤1/2) (hfar:(2:ℝ)^j*(4*V)≤|w.im|) :
    (stripTransform (exactMenuProbe P θ f V) w).re ≤
      (2^P.card*(1/8:ℝ)^(2*(n+1)) + 2*D/Real.cos (1/2)*Real.exp (-V))*(1/16:ℝ)^j := by
  have hVpos : 0<V := by linarith
  have hj : 1≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hy : 4*V≤|w.im| := by nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0≤4*V by positivity)]
  have hypos : 0 < |w.im| := by linarith
  let B := ((1/8:ℝ)*(1/2:ℝ)^j)^(2*(n+1))
  have hb : 0≤B := by positivity
  have hlocal (u:ℝ) (hu:|u-w.im|≤|w.im|/4+V) :
      ‖stripTransform f ((u:ℂ)*Complex.I)‖≤B := by
    have he := abs_sub_abs_le_abs_sub w.im u
    rw [abs_sub_comm w.im u] at he
    have hu' : |w.im|/2≤|u| := by linarith
    have hup : 0 < |u| := by linarith
    have hun : u≠0 := abs_pos.mp hup
    apply (hdec u hun).trans
    apply pow_le_pow_left₀ (by positivity)
    have hden : 0<(2:ℝ)^j := by positivity
    have hs' : (1/2:ℝ)^j = ((2:ℝ)^j)⁻¹ := by rw [one_div,inv_pow]
    rw [hs']
    apply (div_le_iff₀ hup).2
    have h3 : (2:ℝ)^j*(2*V)≤|u| := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0≤(1/8:ℝ)*((2:ℝ)^j)⁻¹ by positivity)
    have h5 : (1/8:ℝ)*((2:ℝ)^j)⁻¹*((2:ℝ)^j*(2*V))=V/4 := by field_simp <;> ring
    rw [h5] at h4
    linarith
  have ht := exactMenuProbe_local_tail P θ f hf hc hs V hVpos D B w.im (|w.im|/4)
    hD hb (by positivity) hglobal hlocal w hw rfl
  have hB : B≤(1/8:ℝ)^(2*(n+1))*(1/16:ℝ)^j := by
    dsimp [B]
    rw [mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h4 : 4*j≤j*(2*(n+1)) := by
      rw [Nat.mul_comm 4 j]
      exact Nat.mul_le_mul_left j (by omega)
    calc
      (1/2:ℝ)^(j*(2*(n+1))) ≤ (1/2:ℝ)^(4*j) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
      _ = (1/16:ℝ)^j := by rw [pow_mul]; norm_num
  have hjnat := nat_add_one_le_two_pow j
  have hfexp : V+4*j≤|w.im|/4 := by
    have hh := mul_le_mul_of_nonneg_right hjnat hVpos.le
    have hJ : (0:ℝ)≤j := by positivity
    have hh' := mul_le_mul_of_nonneg_left hV hJ
    nlinarith
  have hexp4 : Real.exp (-4:ℝ)≤1/16 := by
    rw [Real.exp_neg]
    have hh : (16:ℝ)≤Real.exp 4 := by
      have h := Real.add_one_le_exp (1:ℝ)
      have h1 : (2:ℝ)≤Real.exp 1 := by linarith
      calc
        _ = (2:ℝ)^4 := by norm_num
        _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (16:ℝ))).mpr hh
  have hExp : Real.exp (-(|w.im|/4))≤Real.exp (-V)*(1/16:ℝ)^j := by
    calc
      _ ≤ Real.exp (-V+(-4:ℝ)*j) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-V)*(Real.exp (-4))^j := by rw [Real.exp_add, ← Real.exp_nat_mul]; congr 2 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp4 _) (by positivity)
  have hcos := cos_half_positive
  apply ht.trans
  have h1 := mul_le_mul_of_nonneg_left hB (show 0≤(2:ℝ)^P.card by positivity)
  have h2 := mul_le_mul_of_nonneg_left hExp (show 0≤2*D/Real.cos (1/2) by positivity)
  rw [Real.exp_neg] at h2
  have hh : 2*D/(Real.cos (1/2)*Real.exp (|w.im|/4)) =
      2*D/Real.cos (1/2)*(Real.exp (|w.im|/4))⁻¹ := by ring
  rw [hh]
  nlinarith only [h1,h2]

#print axioms exactProbe_dyadic_tail
end Nightfall.V21.Native

```
## NativeDyadicSum
```lean
import NativeCountInterval
import DyadicFiniteSum

noncomputable section
open NumberField Complex
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.FieldWeilLevels.Xi
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

/-- Actual native zero density supplies the dyadic shell estimate with a
    uniform constant and with the correct dependence on height and width. -/
theorem normalizedNativeXi_dyadic_count (K:Type) [Field K] [NumberField K]
    (ξ:ℂ→ℂ) (hξ:(1:Hecke K).IsXi 1 0 ξ) :
    ∃ C:ℝ, 0≤C ∧ ∀ U:ℝ, ∀ V:ℕ, 1≤V → ∀ j:ℕ, ∀ T:Finset ℂ,
      (∀ z∈T, normalizedNativeXi ξ z=0 ∧ |z.im-U|<(2:ℝ)^(j+1)*(4*(V:ℝ))) →
      ∑ z∈T, (xiDivisor (normalizedNativeXi ξ) z:ℝ) ≤
        C*V*(2:ℝ)^j*(Real.log (|U|+4*V+2)+((j:ℝ)+1)*Real.log 2) := by
  obtain ⟨C,hC,hcount⟩ := normalizedNativeXi_window_count K ξ hξ
  refine ⟨17*C,by positivity,?_⟩
  intro U V hV j T hT
  let M:ℕ := 2^(j+1)*(4*V)
  have hM : (M:ℝ)=(2:ℝ)^(j+1)*(4*(V:ℝ)) := by dsimp [M]; push_cast; ring
  have hh := hcount U M T (fun z hz=>⟨(hT z hz).1,by rw [hM]; exact (hT z hz).2.le⟩)
  have hV' : 1≤(V:ℝ) := by exact_mod_cast hV
  have hj : 1≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hmul : 1≤(V:ℝ)*(2:ℝ)^j := by nlinarith [mul_nonneg (sub_nonneg.mpr hV') (sub_nonneg.mpr hj)]
  have h1 : 2*(M:ℝ)+1≤17*(V:ℝ)*(2:ℝ)^j := by rw [hM,pow_succ]; nlinarith
  have h2 : Real.log (|U|+M+2)≤Real.log (|U|+4*V+2)+((j:ℝ)+1)*Real.log 2 := by
    rw [hM]
    have hp : 1≤(2:ℝ)^(j+1) := one_le_pow₀ (by norm_num)
    have hb : |U|+(2:ℝ)^(j+1)*(4*(V:ℝ))+2≤(|U|+4*(V:ℝ)+2)*(2:ℝ)^(j+1) := by
      nlinarith [mul_nonneg (show 0≤|U|+2 by positivity) (sub_nonneg.mpr hp)]
    calc
      _ ≤ Real.log ((|U|+4*(V:ℝ)+2)*(2:ℝ)^(j+1)) := Real.log_le_log (by positivity) hb
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]; push_cast; ring
  apply hh.trans
  have h3 : 0≤Real.log (|U|+M+2) := Real.log_nonneg (by linarith [abs_nonneg U,show 0≤(M:ℝ) by positivity])
  calc
    _ ≤ (17*(V:ℝ)*(2:ℝ)^j)*C*(Real.log (|U|+4*V+2)+((j:ℝ)+1)*Real.log 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 hC) h2 h3 (by positivity)
    _ = _ := by ring

/-- A finite sum of actual native zero occurrences outside a radius 4V
    has a uniform bound from any dyadic per-occurrence envelope. -/
theorem normalizedNativeXi_finite_dyadic_sum (K:Type) [Field K] [NumberField K]
    (ξ:ℂ→ℂ) (hξ:(1:Hecke K).IsXi 1 0 ξ) :
    ∃ C:ℝ, 0≤C ∧ ∀ U:ℝ, ∀ V:ℕ, 1≤V → ∀ B:ℝ, 0≤B →
      ∀ S:Finset ℂ, ∀ F:ℂ→ℝ,
      (∀ z∈S, normalizedNativeXi ξ z=0 ∧ 4*(V:ℝ)≤|z.im-U|) →
      (∀ z∈S,∀ j:ℕ,(2:ℝ)^j*(4*(V:ℝ))≤|z.im-U|→F z≤B*(1/16:ℝ)^j) →
      ∑ z∈S,(xiDivisor (normalizedNativeXi ξ) z:ℝ)*F z ≤
        C*V*B*(Real.log (|U|+4*V+2)*(8/7)+(64/49)*Real.log 2) := by
  obtain ⟨C,hC,hcount⟩ := normalizedNativeXi_dyadic_count K ξ hξ
  refine ⟨C,hC,?_⟩
  intro U V hV B hB S F hS hF
  haveI := normalizedNativeXi_zeroData K ξ hξ
  have hV' : 0<(V:ℝ) := by exact_mod_cast (show 0<V by omega)
  exact dyadic_finite_sum S (fun z=>|z.im-U|) (fun z=>(xiDivisor (normalizedNativeXi ξ) z:ℝ)) F
    (4*V) V C (Real.log (|U|+4*V+2)) B (by positivity) (by positivity) hC
    (Real.log_nonneg (by linarith [abs_nonneg U])) hB
    (fun z _=>by exact_mod_cast xiDivisor_nonneg (normalizedNativeXi ξ) z)
    (fun z hz=>(hS z hz).2) hF
    (fun j T hsub hh=>hcount U V hV j T (fun z hz=>⟨(hS z (hsub hz)).1,hh z hz⟩))

#print axioms normalizedNativeXi_dyadic_count
#print axioms normalizedNativeXi_finite_dyadic_sum
end Nightfall.V21.Dedekind

```
## NativePairTailSum
```lean
import NativeDyadicSum
import DyadicPointTail
import NativeShiftBounds

noncomputable section
open NumberField Complex ComplexConjugate
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

/-- Actual compact Hermitian probe: the total real zero mass outside
    both shifted windows has the summable dyadic bound. The field
    constant is independent of the menu, the filter and the height. -/
theorem native_pair_tail_finite (K:Type) [Field K] [NumberField K]
    (ξ:ℂ→ℂ) (hξ:(1:Hecke K).IsXi 1 0 ξ) :
    ∃ A:ℝ,0≤A ∧ ∀ (U:ℝ) (V:ℕ),4≤V → ∀ (P:Finset Nat.Primes) (θ:P→ℝ)
      (f:ℝ→ℂ), Continuous f → HasCompactSupport f → (∀ t,f (-t)=conj (f t)) →
      ∀ (C D:ℝ) (n:ℕ),1≤n → 0≤C → 0≤D → 4*C*(n+1:ℕ)≤V →
      (∀ w:ℂ, |w.re|≤1/2 → (stripTransform (exactMenuProbe P θ f V) w).re≤D) →
      (∀ u:ℝ,u≠0→‖stripTransform f ((u:ℂ)*Complex.I)‖≤(C*(n+1:ℕ)/|u|)^(2*(n+1))) →
      ∀ S:Finset ℂ,
      (∀ z∈S, normalizedNativeXi ξ z=0 ∧ 4*(V:ℝ)≤|z.im-U| ∧ 4*(V:ℝ)≤|z.im+U|) →
      ∑ z∈S,(xiDivisor (normalizedNativeXi ξ) z:ℝ)*
        (mellinWindow (realShiftedTest (exactMenuProbe P θ f V) U) z).re ≤
      A*V*(2^P.card*(1/8:ℝ)^(2*(n+1))+2*D/Real.cos (1/2)*Real.exp (-V))*
        (Real.log (|U|+4*V+2)*(8/7)+(64/49)*Real.log 2) := by
  obtain ⟨A,hA,hbound⟩ := normalizedNativeXi_finite_dyadic_sum K ξ hξ
  refine ⟨A,hA,?_⟩
  intro U V hV P θ f hf hc hs C D n hn hC hD hCV hglobal hdec S hS
  haveI := normalizedNativeXi_zeroData K ξ hξ
  have hV' : (4:ℝ)≤V := by exact_mod_cast hV
  have hV1 : 1≤V := by omega
  let B := 2^P.card*(1/8:ℝ)^(2*(n+1))+2*D/Real.cos (1/2)*Real.exp (-(V:ℝ))
  have hB : 0≤B := by dsimp [B]; have hcos := cos_half_positive; positivity
  let h := exactMenuProbe P θ f V
  let F1 (z:ℂ) : ℝ := (stripTransform h (z-1/2-(U:ℂ)*I)).re
  let F2 (z:ℂ) : ℝ := (stripTransform h (conj z-1/2-(U:ℂ)*I)).re
  have hstrip (z:ℂ) (hz:z∈S) := xi_strip (normalizedNativeXi ξ) z (hS z hz).1
  have h1 := hbound U V hV1 B hB S F1 (fun z hz=>⟨(hS z hz).1,(hS z hz).2.1⟩)
    (fun z hz j hfar=>by
      apply exactProbe_dyadic_tail P θ f hf hc hs V C D n hn hV' hC hD hCV hglobal hdec j
      · simp; exact abs_le.mpr ⟨by linarith [(hstrip z hz).1],by linarith [(hstrip z hz).2]⟩
      · simpa [Complex.mul_im] using hfar)
  have h2 := hbound (-U) V hV1 B hB S F2 (fun z hz=>⟨(hS z hz).1,by simpa using (hS z hz).2.2⟩)
    (fun z hz j hfar=>by
      apply exactProbe_dyadic_tail P θ f hf hc hs V C D n hn hV' hC hD hCV hglobal hdec j
      · simp; exact abs_le.mpr ⟨by linarith [(hstrip z hz).1],by linarith [(hstrip z hz).2]⟩
      · have he : (conj z-1/2-(U:ℂ)*I).im = -(z.im-(-U)) := by simp [Complex.mul_im]; ring
        rw [he,abs_neg]
        exact hfar)
  have hSc := sincTest_compact f hc V
  have hScont : Continuous (sincTest f V) := by
    unfold sincTest
    exact hf.mul (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))
  have hhC : Continuous h := sechTest_continuous _ (expandedMenu_continuous P θ _ hScont)
  have hhK : HasCompactSupport h := sechTest_compact _ (expandedMenu_compact P θ _ hSc)
  have he (z:ℂ) : (mellinWindow (realShiftedTest h U) z).re=(F1 z+F2 z)/2 := by
    rw [realShiftedTest_mellin h hhC hhK U z]
    simp [F1,F2,Complex.div_ofNat_re]
  change ∑ z∈S,(xiDivisor (normalizedNativeXi ξ) z:ℝ)*(mellinWindow (realShiftedTest h U) z).re ≤ _
  simp_rw [he,← mul_div_assoc,mul_add]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  rw [abs_neg] at h2
  calc
    _ ≤ A*V*B*(Real.log (|U|+4*V+2)*(8/7)+(64/49)*Real.log 2) := by linarith only [h1,h2]
    _ = _ := by dsimp [B]; simp only [Nat.mul_add]; ring

#print axioms native_pair_tail_finite
end Nightfall.V21.Dedekind

```
## NativeZeroSumAll
```lean
import NativeExactProbeSignal
import NativeZeroConj

noncomputable section
open NumberField Complex Set
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.Thesis RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.Assembly
namespace Nightfall.V21.Dedekind

theorem native_divisor_off_zero (K:Type) [Field K] [NumberField K]
    (ξ:ℂ→ℂ) (hξ:(1:Hecke K).IsXi 1 0 ξ) (z:ℂ) (hz:normalizedNativeXi ξ z≠0) :
    xiDivisor (normalizedNativeXi ξ) z=0 := by
  haveI := normalizedNativeXi_zeroData K ξ hξ
  have ha := (xi_differentiable (normalizedNativeXi ξ)).analyticAt z
  unfold xiDivisor
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (xi_differentiable (normalizedNativeXi ξ))) (mem_univ z)]
  rw [ha.analyticOrderAt_eq_zero.mpr hz]
  rfl

/-- Literal all-complex-point sum, assigning zero weight outside the
    actual zero set. This allows comparison of coinciding zeros. -/
theorem nativeWeightedZeros_all (K:Type) [Field K] [NumberField K]
    (ξ:ℂ→ℂ) (hξ:(1:Hecke K).IsXi 1 0 ξ) (x:ℝ) (hx:1<x) (g:ℝ→ℝ) (hg:IsWindow x g) :
    let a := fun z:ℂ=>(xiDivisor (normalizedNativeXi ξ) z:ℝ)*(mellinWindow g z).re
    Summable a ∧ nativeWeightedZeros ξ g=∑' z,a z := by
  classical
  haveI := normalizedNativeXi_zeroData K ξ hξ
  let Ξ := normalizedNativeXi ξ
  let a := fun z:ℂ=>(xiDivisor Ξ z:ℝ)*(mellinWindow g z).re
  have hs := general_zeroSum_summable Ξ x hx g hg
  have hI : indicator {z:ℂ | Ξ z=0} a = a := by
    funext z
    by_cases hz:Ξ z=0
    · simp [hz]
    · have h0 := native_divisor_off_zero K ξ hξ z hz
      simp [a,Ξ,hz,h0]
  have hsub : Summable (a ∘ (Subtype.val : {z:ℂ | Ξ z=0}→ℂ)) := hs
  have hsum := (summable_subtype_iff_indicator (s:={z:ℂ | Ξ z=0})).mp hsub
  rw [hI] at hsum
  refine ⟨hsum,?_⟩
  unfold nativeWeightedZeros
  have hc := general_zeroSum_summable_complex Ξ x hx g hg
  have hre := hc.hasSum.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
  have ht := hre.tsum_eq
  change (∑' ρ:XiZeros Ξ,((xiDivisor Ξ ρ.val:ℂ)*mellinWindow g ρ.val).re)=_ at ht
  simp only [Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero] at ht
  change (∑' z:XiZeros Ξ,a z.val)=(∑' ρ:XiZeros Ξ,(xiDivisor Ξ ρ.val:ℂ)*mellinWindow g ρ.val).re at ht
  have heq : (∑' z:{z:ℂ | Ξ z=0},a z)=(∑' z:ℂ,indicator {z:ℂ | Ξ z=0} a z) := tsum_subtype _ _
  rw [hI] at heq
  exact ht.symm.trans heq

#print axioms native_divisor_off_zero
#print axioms nativeWeightedZeros_all
end Nightfall.V21.Dedekind

```
## SignedWindowDeduction
```lean
import DyadicFiniteSum

noncomputable section
open Set
open scoped BigOperators
namespace Nightfall.V21.Native

/-- The literal signed local excess, even with coincident zeros, follows
    from a signed weighted sum, small exterior tail and reflection
    symmetry. Returns a finite set of points in the positive window. -/
theorem signed_window_excess {α:Type*} (a b F:α→ℝ) (e:α≃α)
    (p:α→Prop) (D T R:ℝ) (hD:0<D)
    (ha:∀ z,0≤a z) (hb:∀ z,0≤b z)
    (hF:∀ z,0≤F z ∧ F z≤D)
    (he:∀ z,a (e z)-b (e z)=a z-b z)
    (hs:Summable (fun z=>(a z-b z)*F z))
    (hR:R<(∑' z,(a z-b z)*F z))
    (htail:∀ S:Finset α,(∀ z∈S,¬p z ∧ ¬p (e z))→∑ z∈S,a z*F z≤T) :
    ∃ W:Finset α,(∀ z∈W,p z) ∧ R-T<2*D*(∑ z∈W,max (a z-b z) 0) := by
  classical
  obtain ⟨S,hS⟩ : ∃ S:Finset α,R<∑ z∈S,(a z-b z)*F z := by
    by_contra! h
    exact (not_le.mpr hR) (hs.tsum_le_of_sum_le h)
  let L := S.filter p
  let N := S.filter (fun z=>¬p z ∧ p (e z))
  let O := S.filter (fun z=>¬p z ∧ ¬p (e z))
  let u (z:α) := max (a z-b z) 0
  let W := L ∪ N.map e.toEmbedding
  have hW (z:α) (hz:z∈W) : p z := by
    rcases Finset.mem_union.mp hz with h|h
    · exact (Finset.mem_filter.mp h).2
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp hw).2.2
  have hstep (z:α) : (a z-b z)*F z≤D*u z := by
    calc
      _ ≤ u z*F z := mul_le_mul_of_nonneg_right (le_max_left _ _) (hF z).1
      _ ≤ u z*D := mul_le_mul_of_nonneg_left (hF z).2 (le_max_right _ _)
      _ = _ := mul_comm _ _
  have htail' : ∑ z∈O,(a z-b z)*F z≤T :=
    (Finset.sum_le_sum (fun z _=>mul_le_mul_of_nonneg_right (sub_le_self _ (hb z)) (hF z).1)).trans
      (htail O (fun z hz=>(Finset.mem_filter.mp hz).2))
  have hL : ∑ z∈L,(a z-b z)*F z≤D*(∑ z∈W,u z) := by
    calc
      _ ≤ ∑ z∈L,D*u z := Finset.sum_le_sum (fun z _=>hstep z)
      _ = D*(∑ z∈L,u z) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _=>le_max_right _ _)) hD.le
  have hN : ∑ z∈N,(a z-b z)*F z≤D*(∑ z∈W,u z) := by
    calc
      _ ≤ ∑ z∈N,D*u z := Finset.sum_le_sum (fun z _=>hstep z)
      _ = D*(∑ z∈N,u z) := by rw [Finset.mul_sum]
      _ = D*(∑ z∈N.map e.toEmbedding,u z) := by
        rw [Finset.sum_map]
        apply congrArg (fun x:ℝ=>D*x)
        apply Finset.sum_congr rfl
        intro z _
        dsimp [u]
        rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun z _ _=>le_max_right _ _)) hD.le
  have hsplit : ∑ z∈S,(a z-b z)*F z =
      (∑ z∈L,(a z-b z)*F z)+(∑ z∈N,(a z-b z)*F z)+(∑ z∈O,(a z-b z)*F z) := by
    have h1 := Finset.sum_filter_add_sum_filter_not S p (fun z=>(a z-b z)*F z)
    have h2 := Finset.sum_filter_add_sum_filter_not (S.filter (fun z=>¬p z)) (fun z=>p (e z))
      (fun z=>(a z-b z)*F z)
    simp only [Finset.filter_filter] at h2
    change (∑ z∈L,(a z-b z)*F z)+_ = _ at h1
    change (∑ z∈N,(a z-b z)*F z)+(∑ z∈O,(a z-b z)*F z) = _ at h2
    linarith
  refine ⟨W,hW,?_⟩
  rw [hsplit] at hS
  linarith only [hS,hL,hN,htail']

#print axioms signed_window_excess
end Nightfall.V21.Native

```
## NativeSignalBound
```lean
import NativeExactProbeSignal
import NativeGammaBound
import NativeShiftBounds

noncomputable section
open NumberField Complex ComplexConjugate MeasureTheory
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.Assembly RH.FieldWeilLevels.GuinandWeil
open RH.FieldWeilLevels.Formula RH.InputJoins.DedekindFE.Formula
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

theorem central_cos_continuous (x:ℝ) (hx:1<x) (g:ℝ→ℝ) (hg:IsWindow x g) :
    Continuous (cosTransform g) := by
  have h1 : Continuous (fun y:ℝ => (mellinWindow g (criticalPoint y)).re) :=
    Complex.continuous_re.comp ((continuous_iff_continuousAt.mpr (fun z => (mellinWindow_differentiable x hx g hg z).continuousAt)).comp (by unfold criticalPoint; fun_prop))
  convert h1 using 1
  funext y
  have he : mellinWindow g (criticalPoint y) = (cosTransform g y:ℂ) := by
    simpa [criticalPoint,Complex.ofReal_div] using mellinWindow_critical x g hg y
  rw [he]; simp

theorem gamma_contrast_split (x:ℝ) (hx:1<x) (g:ℝ→ℝ) (hg:IsWindow x g) (a b:ℝ) :
    (∫ y:ℝ,cosTransform g y*(a+b*Real.pi/(2*Real.cosh (Real.pi*y)))) =
     2*Real.pi*g 0*a + ∫ y:ℝ,cosTransform g y*b*Real.pi/(2*Real.cosh (Real.pi*y)) := by
  let F := fun y:ℝ=>cosTransform g y*b*Real.pi/(2*Real.cosh (Real.pi*y))
  have hF : Continuous F := by
    exact (((central_cos_continuous x hx g hg).mul continuous_const).mul continuous_const).div
      (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))) (fun y=>by positivity)
  have hi := central_cos_integrable x hx g hg
  have hfi : Integrable F := by
    refine Integrable.mono' (hi.norm.mul_const (|b| * Real.pi/2)) hF.aestronglyMeasurable ?_
    filter_upwards [] with y
    dsimp [F]
    rw [abs_div,abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0<2*Real.cosh (Real.pi*y))]
    have hcos : 1≤Real.cosh (Real.pi*y) := Real.one_le_cosh _
    have hh : 0<2*Real.cosh (Real.pi*y) := by positivity
    calc
      _ ≤ |cosTransform g y| * |b| * Real.pi/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  have he (y:ℝ) : cosTransform g y*(a+b*Real.pi/(2*Real.cosh (Real.pi*y)))=
      cosTransform g y*a+F y := by dsimp [F]; ring
  simp_rw [he]
  rw [integral_add (hi.mul_const a) hfi,integral_mul_const,central_cos_mass x hx g hg]

/-- The actual signed signal admits a linear conductor term plus a
    quantitatively controlled, uniformly bounded signature error. -/
theorem native_exact_probe_error (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (hd:Module.finrank ℚ K=Module.finrank ℚ L)
    (ξK ξL:ℂ→ℂ) (hξK:(1:Hecke K).IsXi 1 0 ξK) (hξL:(1:Hecke L).IsXi 1 0 ξL)
    (P:Finset Nat.Primes) (θ:P→ℝ) (f:ℝ→ℂ) (V δ U R D:ℝ)
    (hR:0<R) (hR':∀ e:P→Fin 3, |primeFrequency P e|+δ≤R)
    (hf:ContDiff ℝ (⊤:ℕ∞) f) (hc:HasCompactSupport f) (hH:∀ t,f (-t)=conj (f t))
    (hs:∀ t,δ≤|t|→f t=0)
    (hIso:∀ (e:P→Fin 3) (n:ℕ),0<n→Real.log n≠primeFrequency P e→δ≤|Real.log n-primeFrequency P e|)
    (hf0:(f 0).im=0) (hD:0≤D)
    (hp:∀ w:ℂ,|w.re|≤1/2→0≤(stripTransform (exactMenuProbe P θ f V) w).re ∧
      (stripTransform (exactMenuProbe P θ f V) w).re≤D) :
    let g := realShiftedTest (exactMenuProbe P θ f V) U
    let E := (f 0).re
    |Real.pi*(nativeWeightedZeros ξK g-nativeWeightedZeros ξL g) -
      (2*Real.pi*E*(Real.log (discr K).natAbs-Real.log (discr L).natAbs) -
       4*Real.pi*E*(∑ p:P, Real.log (p.val.val:ℝ)*
        ((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)*
        Real.cos (θ p-U*Real.log (p.val.val:ℝ))/(p.val.val+1)))| ≤
        D * |nativeB K-nativeB L| * Real.pi/2*(∫ y:ℝ,(1+y^2)⁻¹) := by
  let h := exactMenuProbe P θ f V
  let g := realShiftedTest h U
  let x := Real.exp (2*R)
  have hx : 1<x := Real.one_lt_exp_iff.mpr (by linarith)
  have hh := exactMenuProbe_regular P θ f hf hc hH V
  have hg : IsWindow x g := realShiftedTest_isWindow h hh.1 hh.2.2 R U hR
    (exactMenuProbe_support P θ f V δ R hs hR')
  have hsig := native_exact_probe_signal K L hd ξK ξL hξK hξL P θ f V δ U R hR hR' hf hc hH hs hIso hf0
  dsimp only at hsig
  change Real.pi*(nativeWeightedZeros ξK g-nativeWeightedZeros ξL g)=_ at hsig
  rw [gamma_contrast_split x hx g hg] at hsig
  have he (y:ℝ) : mellinWindow g (criticalPoint y)=(cosTransform g y:ℂ) := by
    simpa [criticalPoint,Complex.ofReal_div] using mellinWindow_critical x g hg y
  have hbd (y:ℝ) : 0≤cosTransform g y ∧ cosTransform g y≤D := by
    have hz : 0≤(criticalPoint y).re ∧ (criticalPoint y).re≤1 := by unfold criticalPoint; simp; norm_num
    have h1 := realShiftedTest_positive h hh.1.continuous hh.2.1 U (criticalPoint y) hz (fun w hw=>(hp w hw).1)
    have h2 := realShiftedTest_upper h hh.1.continuous hh.2.1 U D (criticalPoint y) hz (fun w hw=>(hp w hw).2)
    change 0≤(mellinWindow g (criticalPoint y)).re at h1
    change (mellinWindow g (criticalPoint y)).re≤D at h2
    rw [he] at h1 h2
    exact ⟨by simpa using h1,by simpa using h2⟩
  have herr := gamma_error_bound D (nativeB K-nativeB L) g hD (central_cos_continuous x hx g hg) hbd
  have hcenter : g 0=(f 0).re := shiftedExact_center P θ f V δ U hs hIso
  rw [hcenter] at hsig
  let a := 2*Real.pi*(f 0).re*(Real.log (discr K).natAbs-Real.log (discr L).natAbs)
  let b := 4*Real.pi*(f 0).re*(∑ p:P, Real.log (p.val.val:ℝ)*
        ((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)*
        Real.cos (θ p-U*Real.log (p.val.val:ℝ))/(p.val.val+1))
  let Q := ∫ y:ℝ,cosTransform g y*(nativeB K-nativeB L)*Real.pi/(2*Real.cosh (Real.pi*y))
  change Real.pi*(nativeWeightedZeros ξK g-nativeWeightedZeros ξL g)=a+Q-b at hsig
  change |Real.pi*(nativeWeightedZeros ξK g-nativeWeightedZeros ξL g)-(a-b)|≤_
  rw [hsig,show a+Q-b-(a-b)=Q by ring]
  exact herr

#print axioms central_cos_continuous
#print axioms gamma_contrast_split
#print axioms native_exact_probe_error
end Nightfall.V21.Dedekind

```
## NativeWindowFromSignal
```lean
import NativePairTailSum
import NativeZeroSumAll
import SignedWindowDeduction

noncomputable section
open NumberField Complex ComplexConjugate
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.Thesis RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

/-- Deduce literal occurrence excess in the high positive window from
    the native signed spectral sum, without counting coinciding zeros
    twice or replacing complex-coordinate equality by ordinate equality. -/
theorem native_window_from_signal (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ξK ξL:ℂ→ℂ) (hξK:(1:Hecke K).IsXi 1 0 ξK) (hξL:(1:Hecke L).IsXi 1 0 ξL) :
    ∃ A:ℝ,0≤A ∧ ∀ (U:ℝ) (V:ℕ),4≤V → ∀ (P:Finset Nat.Primes) (θ:P→ℝ)
      (f:ℝ→ℂ), ContDiff ℝ (⊤:ℕ∞) f → HasCompactSupport f → (∀ t,f (-t)=conj (f t)) →
      ∀ (C D R:ℝ) (n:ℕ),1≤n → 0≤C → 0<D → 4*C*(n+1:ℕ)≤V →
      (∀ w:ℂ, |w.re|≤1/2 → 0≤(stripTransform (exactMenuProbe P θ f V) w).re ∧
        (stripTransform (exactMenuProbe P θ f V) w).re≤D) →
      (∀ u:ℝ,u≠0→‖stripTransform f ((u:ℂ)*Complex.I)‖≤(C*(n+1:ℕ)/|u|)^(2*(n+1))) →
      (∀ t, exactMenuProbe P θ f V t≠0 → |t|≤R) → 0<R →
      ∀ s:ℝ, s < nativeWeightedZeros ξK (realShiftedTest (exactMenuProbe P θ f V) U)-
        nativeWeightedZeros ξL (realShiftedTest (exactMenuProbe P θ f V) U) →
      ∃ W:Finset ℂ, (∀ z∈W, |z.im-U|<4*(V:ℝ)) ∧
      s-A*V*(2^P.card*(1/8:ℝ)^(2*(n+1))+2*D/Real.cos (1/2)*Real.exp (-V))*
        (Real.log (|U|+4*V+2)*(8/7)+(64/49)*Real.log 2) <
          2*D*(∑ z∈W,max ((xiDivisor (normalizedNativeXi ξK) z:ℝ)-
            (xiDivisor (normalizedNativeXi ξL) z:ℝ)) 0) := by
  classical
  obtain ⟨A,hA,htail⟩ := native_pair_tail_finite K ξK hξK
  refine ⟨A,hA,?_⟩
  intro U V hV P θ f hf hc hs C D R n hn hC hD hCV hp hdec hR' hR s hsig
  haveI := normalizedNativeXi_zeroData K ξK hξK
  haveI := normalizedNativeXi_zeroData L ξL hξL
  let ΞK := normalizedNativeXi ξK
  let ΞL := normalizedNativeXi ξL
  let h := exactMenuProbe P θ f V
  let g := realShiftedTest h U
  let a (z:ℂ) := (xiDivisor ΞK z:ℝ)
  let b (z:ℂ) := (xiDivisor ΞL z:ℝ)
  let F (z:ℂ) := max 0 (min D (mellinWindow g z).re)
  let p (z:ℂ) := |z.im-U|<4*(V:ℝ)
  let e : ℂ≃ℂ := ⟨conj,conj,Complex.conj_conj,Complex.conj_conj⟩
  have hh := exactMenuProbe_regular P θ f hf hc hs V
  let x := Real.exp (2*R)
  have hx : 1<x := Real.one_lt_exp_iff.mpr (by linarith)
  have hg : IsWindow x g := realShiftedTest_isWindow h hh.1 hh.2.2 R U hR hR'
  have hF (z:ℂ) : 0≤F z ∧ F z≤D := ⟨le_max_left _ _,max_le hD.le (min_le_left _ _)⟩
  have hFe (z:ℂ) (hz:ΞK z=0 ∨ ΞL z=0) : F z=(mellinWindow g z).re := by
    have hz' : 0≤z.re ∧ z.re≤1 := by
      rcases hz with hK|hL
      · exact ⟨(xi_strip ΞK z hK).1.le,(xi_strip ΞK z hK).2.le⟩
      · exact ⟨(xi_strip ΞL z hL).1.le,(xi_strip ΞL z hL).2.le⟩
    have hlo := realShiftedTest_positive h hh.1.continuous hh.2.1 U z hz' (fun w hw=>(hp w hw).1)
    have hhi := realShiftedTest_upper h hh.1.continuous hh.2.1 U D z hz' (fun w hw=>(hp w hw).2)
    have hmin : 0 ≤ min D (mellinWindow g z).re := le_min hD.le hlo
    exact (max_eq_right hmin).trans (min_eq_right hhi)
  have hae (z:ℂ) : a z*F z=a z*(mellinWindow g z).re := by
    by_cases hz:ΞK z=0
    · rw [hFe z (Or.inl hz)]
    · have h0 := native_divisor_off_zero K ξK hξK z hz
      dsimp [a,ΞK]; rw [h0]; simp
  have hbe (z:ℂ) : b z*F z=b z*(mellinWindow g z).re := by
    by_cases hz:ΞL z=0
    · rw [hFe z (Or.inr hz)]
    · have h0 := native_divisor_off_zero L ξL hξL z hz
      dsimp [b,ΞL]; rw [h0]; simp
  obtain ⟨ha0,haz⟩ := nativeWeightedZeros_all K ξK hξK x hx g hg
  obtain ⟨hb0,hbz⟩ := nativeWeightedZeros_all L ξL hξL x hx g hg
  dsimp only at ha0 haz hb0 hbz
  have ha' : Summable (fun z=>a z*F z) := ha0.congr (fun z=>(hae z).symm)
  have hb' : Summable (fun z=>b z*F z) := hb0.congr (fun z=>(hbe z).symm)
  have hsum : Summable (fun z=>(a z-b z)*F z) := (ha'.sub hb').congr (fun z=>by ring)
  have hsumval : (∑' z,(a z-b z)*F z)=nativeWeightedZeros ξK g-nativeWeightedZeros ξL g := by
    simp_rw [sub_mul]
    rw [ha'.tsum_sub hb',haz,hbz]
    simp_rw [hae,hbe]
    rfl
  let T := A*V*(2^P.card*(1/8:ℝ)^(2*(n+1))+2*D/Real.cos (1/2)*Real.exp (-(V:ℝ)))*
        (Real.log (|U|+4*V+2)*(8/7)+(64/49)*Real.log 2)
  have htail' (S:Finset ℂ) (hS:∀ z∈S,¬p z ∧ ¬p (e z)) : ∑ z∈S,a z*F z≤T := by
    let S' := S.filter (fun z=>ΞK z=0)
    have heq : (∑ z∈S',a z*F z)=(∑ z∈S,a z*F z) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases h0:ΞK z=0
      · simp [h0]
      · have hz0 := native_divisor_off_zero K ξK hξK z h0
        simp [h0,a,ΞK,hz0]
    rw [←heq]
    simp_rw [hae]
    exact htail U V hV P θ f hf.continuous hc hs C D n hn hC hD.le hCV
      (fun w hw=>(hp w hw).2) hdec S' (fun z hz=>by
        have h := Finset.mem_filter.mp hz
        have hh := hS z h.1
        refine ⟨h.2,le_of_not_gt hh.1,?_⟩
        have hneg : (e z).im-U=-(z.im+U) := by show (conj z).im-U=_; simp; ring
        have ho : 4*(V:ℝ)≤|(e z).im-U| := le_of_not_gt hh.2
        rwa [hneg,abs_neg] at ho)
  have he (z:ℂ) : a (e z)-b (e z)=a z-b z := by
    dsimp [a,b,e,ΞK,ΞL]
    rw [normalizedNativeXi_divisor_conj K ξK hξK,normalizedNativeXi_divisor_conj L ξL hξL]
  exact signed_window_excess a b F e p D T s hD (fun z=>xiDivisor_nonneg ΞK z)
    (fun z=>xiDivisor_nonneg ΞL z) hF he hsum (by rw [hsumval]; exact hsig) htail'

#print axioms native_window_from_signal
end Nightfall.V21.Dedekind

```
## LoglogWidth
```lean
import TailLimits
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
open Filter
open scoped Topology
namespace Nightfall.V21.Native

def probeOrder (U:ℝ) : ℕ := ⌈4*Real.log (Real.log U)⌉₊+1
def probeWidth (M:ℕ) (U:ℝ) : ℕ := M*(probeOrder U+1)
def probeCountLog (U:ℝ) (V:ℕ) : ℝ :=
  Real.log (|U|+4*V+2)*(8/7)+(64/49)*Real.log 2

theorem probe_width_bounds (M:ℕ) (hM:1≤M) (U:ℝ) (hU:Real.exp (Real.exp 1)≤U) :
    let n := probeOrder U
    let V := probeWidth M U
    1≤n ∧ 4*(M:ℝ)*Real.log (Real.log U)≤V ∧
    (V:ℝ)≤7*(M:ℝ)*Real.log (Real.log U) ∧
    (V:ℝ)≤7*(M:ℝ)*Real.log U ∧
    0≤probeCountLog U V ∧ probeCountLog U V≤(8*(3+28*(M:ℝ))+2)*Real.log U ∧
    (1/8:ℝ)^(2*(n+1)) ≤ (Real.log U)⁻¹^4 ∧
    Real.exp (-(V:ℝ))≤(Real.log U)⁻¹^4 := by
  let n := probeOrder U
  let V := probeWidth M U
  let L := Real.log U
  let l := Real.log L
  have hUp : 0<U := lt_of_lt_of_le (Real.exp_pos _) hU
  have hL : Real.exp 1≤L := by rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hU
  have hL1 : 1≤L := (Real.one_lt_exp_iff.mpr (by norm_num)).le.trans hL
  have hl1 : 1≤l := by rw [← Real.log_exp (1:ℝ)]; exact Real.log_le_log (Real.exp_pos _) hL
  have hlL : l≤L := (Real.log_le_sub_one_of_pos (by linarith : 0<L)).trans (by linarith)
  have hM' : 1≤(M:ℝ) := by exact_mod_cast hM
  have hn : 1≤n := by dsimp [n,probeOrder]; omega
  have hnlow : 4*l≤(n+1:ℕ) := by
    have h := Nat.le_ceil (4*l)
    dsimp [n,probeOrder]; push_cast
    change 4*l≤_ at h
    simpa [l,L] using (show 4*l≤(⌈4*l⌉₊:ℝ)+1+1 by linarith)
  have hnupper : ((n+1:ℕ):ℝ)≤7*l := by
    have h := Nat.ceil_lt_add_one (show 0≤4*l by positivity)
    dsimp [n,probeOrder]; push_cast
    change (⌈4*l⌉₊:ℝ)+1+1≤7*l
    linarith
  have hV : (V:ℝ)=(M:ℝ)*(n+1:ℕ) := by dsimp [V,probeWidth,n]; push_cast; rfl
  have hvlo : 4*(M:ℝ)*l≤V := by rw [hV]; nlinarith [mul_le_mul_of_nonneg_left hnlow (show 0≤(M:ℝ) by positivity)]
  have hvhi : (V:ℝ)≤7*(M:ℝ)*l := by rw [hV]; nlinarith [mul_le_mul_of_nonneg_left hnupper (show 0≤(M:ℝ) by positivity)]
  have hvL : (V:ℝ)≤7*(M:ℝ)*L := hvhi.trans (mul_le_mul_of_nonneg_left hlL (by positivity))
  have hU1 : 1≤U := by rw [← Real.log_nonneg_iff hUp]; linarith
  have hlog : Real.log (|U|+4*V+2)≤(3+28*(M:ℝ))*L := by
    rw [abs_of_pos hUp]
    have hm : U+4*V+2≤U*(1+4*V+2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hU1) (show 0≤4*(V:ℝ)+2 by positivity)]
    calc
      _ ≤ Real.log (U*(1+4*V+2)) := Real.log_le_log (by positivity) hm
      _ = L+Real.log (1+4*V+2) := by rw [Real.log_mul hUp.ne' (by positivity)]
      _ ≤ L+(4*V+2) := by linarith [Real.log_le_sub_one_of_pos (show 0<1+4*(V:ℝ)+2 by positivity)]
      _ ≤ _ := by nlinarith
  have hcount0 : 0≤probeCountLog U V := by
    unfold probeCountLog
    exact add_nonneg (mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg U,show 0≤(V:ℝ) by positivity])) (by norm_num))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hcount : probeCountLog U V≤(8*(3+28*(M:ℝ))+2)*L := by
    unfold probeCountLog
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    have h3 : 0≤(3+28*(M:ℝ))*L := by positivity
    linarith
  have hq : (1/8:ℝ)≤Real.exp (-1) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith [Real.exp_one_lt_three])
  have hE : Real.exp (-4*l)=L⁻¹^4 := by
    rw [show -4*l=-(4:ℝ)*Real.log L by rfl,show -(4:ℝ)*Real.log L = -(4*Real.log L) by ring,
      Real.exp_neg,show 4*Real.log L=(4:ℕ)*Real.log L by norm_num,Real.exp_nat_mul,
      Real.exp_log (by linarith : 0<L),inv_pow]
  have hqN : (1/8:ℝ)^(2*(n+1))≤L⁻¹^4 := by
    calc
      _ ≤ (Real.exp (-1))^(2*(n+1)) := pow_le_pow_left₀ (by norm_num) hq _
      _ = Real.exp (-(2:ℝ)*(n+1:ℕ)) := by rw [← Real.exp_nat_mul]; push_cast; congr 1 <;> ring
      _ ≤ Real.exp (-4*l) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := hE
  have hexp : Real.exp (-(V:ℝ))≤L⁻¹^4 := by
    rw [←hE]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hM' (show 0≤4*l by positivity)]
  exact ⟨hn,hvlo,hvhi,hvL,hcount0,hcount,hqN,hexp⟩

/-- Tail decay with integer widths on the actual log-log scale. -/
theorem probe_loglog_limits (M:ℕ) (hM:1≤M) :
    Tendsto (fun U:ℝ=>(probeWidth M U:ℝ)*(1/8:ℝ)^(2*(probeOrder U+1))*probeCountLog U (probeWidth M U)) atTop (𝓝 0) ∧
    Tendsto (fun U:ℝ=>Real.exp (-(probeWidth M U:ℝ))*probeCountLog U (probeWidth M U)) atTop (𝓝 0) ∧
    Tendsto (fun U:ℝ=>(probeWidth M U:ℝ)⁻¹) atTop (𝓝 0) := by
  let Q := 8*(3+28*(M:ℝ))+2
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hL := Real.tendsto_log_atTop
  have h2 : Tendsto (fun U:ℝ=>(Real.log U)⁻¹^2) atTop (𝓝 0) := by
    simpa using (hL.inv_tendsto_atTop).pow 2
  have h3 : Tendsto (fun U:ℝ=>(Real.log U)⁻¹^3) atTop (𝓝 0) := by
    simpa using (hL.inv_tendsto_atTop).pow 3
  constructor
  · refine squeeze_zero' (f:=fun U:ℝ=> (probeWidth M U:ℝ)*(1/8:ℝ)^(2*(probeOrder U+1))*probeCountLog U (probeWidth M U))
      (g:=fun U:ℝ=>7*(M:ℝ)*Q*(Real.log U)⁻¹^2) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with U hU
      obtain ⟨_,_,_,_,hc0,_,_,_⟩ := probe_width_bounds M hM U hU
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with U hU
      obtain ⟨_,_,_,hvL,hc0,hc,hq,_⟩ := probe_width_bounds M hM U hU
      have hlog : 0<Real.log U := by
        have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) hU
        rw [Real.log_exp] at h
        linarith [Real.exp_pos (1:ℝ)]
      calc
        _ ≤ (7*(M:ℝ)*Real.log U)*(Real.log U)⁻¹^4*(Q*Real.log U) :=
          mul_le_mul (mul_le_mul hvL hq (by positivity) (by positivity)) hc hc0 (by positivity)
        _ = _ := by field_simp [hlog.ne'] <;> ring
    · simpa using h2.const_mul (7*(M:ℝ)*Q)
  constructor
  · refine squeeze_zero' (f:=fun U:ℝ=>Real.exp (-(probeWidth M U:ℝ))*probeCountLog U (probeWidth M U))
      (g:=fun U:ℝ=>Q*(Real.log U)⁻¹^3) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with U hU
      obtain ⟨_,_,_,_,hc0,_,_,_⟩ := probe_width_bounds M hM U hU
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with U hU
      obtain ⟨_,_,_,_,hc0,hc,_,he⟩ := probe_width_bounds M hM U hU
      have hlog : 0<Real.log U := by
        have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) hU
        rw [Real.log_exp] at h
        linarith [Real.exp_pos (1:ℝ)]
      calc
        _ ≤ (Real.log U)⁻¹^4*(Q*Real.log U) := mul_le_mul he hc hc0 (by positivity)
        _ = _ := by field_simp [hlog.ne'] <;> ring
    · simpa using h3.const_mul Q
  · have hw : Tendsto (fun U:ℝ=>(probeWidth M U:ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop
        (f₁:=fun U:ℝ=>4*(M:ℝ)*Real.log (Real.log U)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with U hU
        exact (probe_width_bounds M hM U hU).2.1
      · exact Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp hL)
    exact hw.inv_tendsto_atTop

#print axioms probe_width_bounds
#print axioms probe_loglog_limits
end Nightfall.V21.Native

```
## NativePhaseSignal
```lean
import NativeSignalBound
import DedekindPowerContrast

noncomputable section
open NumberField Complex ComplexConjugate
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Conductors GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

def phaseOpposite (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (P:Finset Nat.Primes) (U:ℝ) (p:P) : ℝ :=
  U*Real.log (p.val.val:ℝ) +
    if (0:ℝ)≤((ofNorm K p.val.val).card:ℝ)-(ofNorm L p.val.val).card then Real.pi else 0

theorem phaseOpposite_signal (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (P:Finset Nat.Primes) (U:ℝ) (p:P) :
    ((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)*
      Real.cos (phaseOpposite K L P U p-U*Real.log (p.val.val:ℝ)) =
      - |((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)| := by
  unfold phaseOpposite
  rw [add_comm,add_sub_cancel_right]
  split
  · rename_i h
    rw [Real.cos_pi,abs_of_nonneg h]
    ring
  · rename_i h
    rw [Real.cos_zero,abs_of_neg (lt_of_not_ge h)]
    ring

theorem native_probe_phase_signal (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (hd:Module.finrank ℚ K=Module.finrank ℚ L)
    (ξK ξL:ℂ→ℂ) (hξK:(1:Hecke K).IsXi 1 0 ξK) (hξL:(1:Hecke L).IsXi 1 0 ξL)
    (P:Finset Nat.Primes) (f:ℝ→ℂ) (V δ U R D:ℝ)
    (hR:0<R) (hR':∀ e:P→Fin 3, |primeFrequency P e|+δ≤R)
    (hf:ContDiff ℝ (⊤:ℕ∞) f) (hc:HasCompactSupport f) (hH:∀ t,f (-t)=conj (f t))
    (hs:∀ t,δ≤|t|→f t=0)
    (hIso:∀ (e:P→Fin 3) (n:ℕ),0<n→Real.log n≠primeFrequency P e→δ≤|Real.log n-primeFrequency P e|)
    (hf0:(f 0).im=0) (hE:0<(f 0).re) (hD:0≤D)
    (hp:∀ w:ℂ,|w.re|≤1/2→0≤(stripTransform (exactMenuProbe P (phaseOpposite K L P U) f V) w).re ∧
      (stripTransform (exactMenuProbe P (phaseOpposite K L P U) f V) w).re≤D)
    (hmenu: |Real.log (discr K).natAbs-Real.log (discr L).natAbs|+1 ≤
      ∑ p:P, |((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)| * Real.log (p.val.val:ℝ)/(p.val.val+1))
    (herr:D * |nativeB K-nativeB L| * Real.pi/2*(∫ y:ℝ,(1+y^2)⁻¹)≤Real.pi*(f 0).re) :
    let g := realShiftedTest (exactMenuProbe P (phaseOpposite K L P U) f V) U
    (f 0).re < nativeWeightedZeros ξK g-nativeWeightedZeros ξL g := by
  let g := realShiftedTest (exactMenuProbe P (phaseOpposite K L P U) f V) U
  let E := (f 0).re
  let a := Real.log (discr K).natAbs-Real.log (discr L).natAbs
  let S := ∑ p:P, |((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)| * Real.log (p.val.val:ℝ)/(p.val.val+1)
  have h := native_exact_probe_error K L hd ξK ξL hξK hξL P (phaseOpposite K L P U) f V δ U R D hR hR' hf hc hH hs hIso hf0 hD hp
  dsimp only at h
  have heq : (∑ p:P, Real.log (p.val.val:ℝ)*
        ((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)*
        Real.cos (phaseOpposite K L P U p-U*Real.log (p.val.val:ℝ))/(p.val.val+1)) = -S := by
    dsimp [S]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_assoc,phaseOpposite_signal]
    ring
  rw [heq] at h
  have hb := (abs_le.mp (h.trans herr)).1
  change |a|+1≤S at hmenu
  change -(Real.pi*E)≤Real.pi*(nativeWeightedZeros ξK g-nativeWeightedZeros ξL g)-(2*Real.pi*E*a-4*Real.pi*E*(-S)) at hb
  have hSa : 1≤S+a := by linarith [neg_abs_le a]
  have hS : 1≤S := by linarith [abs_nonneg a]
  have hsum : 4≤2*a+4*S := by linarith
  have hpE : 0<Real.pi*E := by positivity
  have hcalc := mul_le_mul_of_nonneg_left hsum hpE.le
  have hpos : Real.pi*E < Real.pi*(nativeWeightedZeros ξK g-nativeWeightedZeros ξL g) := by
    nlinarith only [hb,hcalc,hpE]
  change E < nativeWeightedZeros ξK g-nativeWeightedZeros ξL g
  by_contra! hh
  have hle := mul_le_mul_of_nonneg_left hh Real.pi_pos.le
  exact (not_le.mpr hpos) hle

/-- A single genuine unramified coefficient discrepancy supplies a
    menu strong enough to overwhelm either conductor sign. -/
theorem native_power_big_menu (K L:IntermediateField ℚ Qbar) [NumberField K] [NumberField L]
    {p j:ℕ} (hp:p.Prime) (hj:0<j)
    (hK:inertia p≤K.fixingSubgroup) (hL:inertia p≤L.fixingSubgroup)
    (hneq:nativeDedekindLogCoeff K (p^j)≠nativeDedekindLogCoeff L (p^j)) :
    ∃ P:Finset Nat.Primes,
      |Real.log (discr K).natAbs-Real.log (discr L).natAbs|+1 ≤
      ∑ p:P, |((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)| * Real.log (p.val.val:ℝ)/(p.val.val+1) := by
  obtain ⟨P,_,hP⟩ := native_dedekind_contrast_from_one_power K L hp hj hK hL hneq
    (|Real.log (discr K).natAbs-Real.log (discr L).natAbs|+1)
  refine ⟨P,?_⟩
  apply hP.le.trans_eq
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro q _
  rw [nativeLogCoeff_prime_card K q.val.prop,nativeLogCoeff_prime_card L q.val.prop]

#print axioms phaseOpposite_signal
#print axioms native_probe_phase_signal
#print axioms native_power_big_menu
end Nightfall.V21.Dedekind

```
## NativeLoglogTheorem
```lean
import NativePhaseSignal
import NativeWindowFromSignal
import ConcreteFixedProbeFamily
import LoglogWidth

noncomputable section
open NumberField Complex ComplexConjugate MeasureTheory Filter
open GaussianFoundations GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.Thesis RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open Nightfall.V21.Native
open scoped SchwartzMap Topology
namespace Nightfall.V21.Dedekind

/-- The actual positive-direction short-window occurrence excess follows
    from one finite arithmetic contrast menu. Constants are uniform in
    height; the width and the number of excess occurrences are both
    proportional to log log U. No RH assumption. -/
theorem native_loglog_excess_from_menu (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (hd:Module.finrank ℚ K=Module.finrank ℚ L)
    (ξK ξL:ℂ→ℂ) (hξK:(1:Hecke K).IsXi 1 0 ξK) (hξL:(1:Hecke L).IsXi 1 0 ξL)
    (P:Finset Nat.Primes)
    (hmenu: |Real.log (discr K).natAbs-Real.log (discr L).natAbs|+1 ≤
      ∑ p:P, |((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)| * Real.log (p.val.val:ℝ)/(p.val.val+1)) :
    ∃ A>0, ∃ c>0, ∀ᶠ U:ℝ in atTop, ∃ W:Finset ℂ,
      (∀ z∈W, |z.im-U|<A*Real.log (Real.log U)) ∧
      c*Real.log (Real.log U) ≤ ∑ z∈W,
      max ((xiDivisor (normalizedNativeXi ξK) z:ℝ)-(xiDivisor (normalizedNativeXi ξL) z:ℝ)) 0 := by
  classical
  obtain ⟨δ,hδ,hiso⟩ := primeFrequency_isolation P
  obtain ⟨C,hC,hfamily⟩ := fixed_probe_family δ hδ
  obtain ⟨A,hA,hwin⟩ := native_window_from_signal K L ξK ξL hξK hξL
  let M : ℕ := ⌈4*C⌉₊+4
  have hM : 4≤M := by dsimp [M]; omega
  have hM1 : 1≤M := by omega
  have hMC : 4*C≤(M:ℝ) := by
    have hh := Nat.le_ceil (4*C)
    dsimp [M]; push_cast; linarith
  have hMpos : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  let R := (∑ e:P→Fin 3, |primeFrequency P e|)+δ+1
  have hR : 0<R := by positivity
  have hR' (e:P→Fin 3) : |primeFrequency P e|+δ≤R := by
    have hh := Finset.single_le_sum (f:=fun e:P→Fin 3=>|primeFrequency P e|) (fun i _=>abs_nonneg _) (Finset.mem_univ e)
    dsimp [R]; linarith
  let K0 := (2:ℝ)^P.card*Real.pi
  have hK0 : 0<K0 := by dsimp [K0]; positivity
  let G := |nativeB K-nativeB L| * Real.pi/2*(∫ y:ℝ,(1+y^2)⁻¹)
  have hG : 0≤G := by
    dsimp [G]
    have hI : 0≤∫ y:ℝ,(1+y^2)⁻¹ := integral_nonneg (fun _=>by positivity)
    positivity
  obtain ⟨hlim1,hlim2,hlim3⟩ := probe_loglog_limits M hM1
  have hcos := cos_half_positive
  let t1 := A*(δ/2)*(2:ℝ)^P.card
  let t2 := A*2*K0/Real.cos (1/2)
  have hlim := (hlim1.const_mul t1).add (hlim2.const_mul t2)
  have htend : Tendsto (fun U:ℝ =>
      t1*((probeWidth M U:ℝ)*(1/8:ℝ)^(2*(probeOrder U+1))*probeCountLog U (probeWidth M U))+
      t2*(Real.exp (-(probeWidth M U:ℝ))*probeCountLog U (probeWidth M U))) atTop (𝓝 0) := by
    simpa using hlim
  have hgamma : Tendsto (fun U:ℝ=>K0*G*(probeWidth M U:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hlim3.const_mul (K0*G)
  have htSmall := (tendsto_order.mp htend).2 (1/2:ℝ) (by norm_num)
  have hgSmall := (tendsto_order.mp hgamma).2 Real.pi Real.pi_pos
  refine ⟨28*(M:ℝ),by positivity,(M:ℝ)/K0,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),htSmall,hgSmall] with U hU hts hgs
  let n := probeOrder U
  let V := probeWidth M U
  obtain ⟨hn,hvlo,hvhi,hvL,hcount0,hcount,hq,hexp⟩ := probe_width_bounds M hM1 U hU
  have hv4 : 4≤V := by dsimp [V,probeWidth]; exact hM.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hvp : 0<(V:ℝ) := by exact_mod_cast (show 0<V by omega)
  have hvC : 4*C*(n+1:ℕ)≤(V:ℝ) := by
    change 4*C*(n+1:ℕ)≤((M*(n+1)):ℕ)
    push_cast
    exact mul_le_mul_of_nonneg_right hMC (by positivity)
  obtain ⟨g,hgc,hm,hge,hgr,hgsupp,hEn,hdecay⟩ := hfamily n
  let f := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g
  let E := ∫ t:ℝ,‖g t‖^2
  have hE : 0<E := selfConv_energy_pos g (by rw [hm]; norm_num)
  have hEc : f 0=(E:ℂ) := real_even_selfConv_center g hge (fun t=>(hgr t).1)
  have hEre : (f 0).re=E := by rw [hEc,Complex.ofReal_re]
  have hEim : (f 0).im=0 := by rw [hEc,Complex.ofReal_im]
  have hfc : HasCompactSupport (f:ℝ→ℂ) := smoothPowers_compact g (δ/4) (by positivity) hgsupp 1
  have hfe := convolution_even g g hge hge
  have hfr := convolution_real_nonneg g g hgc hgr hgr
  have hH (t:ℝ) : f (-t)=conj (f t) := by
    rw [show f (-t)=f t from hfe t]
    have him : (f t).im=0 := (hfr t).1
    apply Complex.ext <;> simp [him]
  have hs (t:ℝ) (ht:δ≤|t|) : f t=0 := by
    by_contra hnz
    have hh := smoothPowers_support g (δ/4) hgsupp 1 t hnz
    norm_num at hh
    linarith
  let θ := phaseOpposite K L P U
  let D := K0*E/(V:ℝ)
  have hD : 0<D := by positivity
  have hp (w:ℂ) (hw:|w.re|≤1/2) :
      0≤(stripTransform (exactMenuProbe P θ f V) w).re ∧
      (stripTransform (exactMenuProbe P θ f V) w).re≤D := exactMenuProbe_bounds P θ g hgc hge hgr V hvp w hw
  have herr : D * |nativeB K-nativeB L| * Real.pi/2*(∫ y:ℝ,(1+y^2)⁻¹)≤Real.pi*(f 0).re := by
    rw [hEre]
    have hgs' : K0*G*(V:ℝ)⁻¹<Real.pi := hgs
    have hh := mul_le_mul_of_nonneg_right hgs'.le hE.le
    dsimp [G] at hh
    dsimp [D]
    convert hh using 1 <;> ring
  have hsig := native_probe_phase_signal K L hd ξK ξL hξK hξL P f V δ U R D hR hR'
    (f.smooth _) hfc hH hs hiso hEim (by rwa [hEre]) hD.le hp hmenu herr
  rw [hEre] at hsig
  have hWs := hwin U V hv4 P θ f (f.smooth _) hfc hH C D R n hn hC.le hD hvC hp hdecay
    (exactMenuProbe_support P θ f V δ R hs hR') hR E hsig
  obtain ⟨W,hW,hex⟩ := hWs
  let Q := probeCountLog U V
  let B := (2:ℝ)^P.card*(1/8:ℝ)^(2*(n+1))+2*D/Real.cos (1/2)*Real.exp (-(V:ℝ))
  have hts' : t1*((V:ℝ)*(1/8:ℝ)^(2*(n+1))*Q)+t2*(Real.exp (-(V:ℝ))*Q)<1/2 := hts
  have hQ : 0≤Q := hcount0
  have htail : A*(V:ℝ)*B*Q≤E/2 := by
    have hsmall := mul_le_mul_of_nonneg_right hts'.le hE.le
    have hh : 1≤δ/2*E := hEn
    have h1 : A*(V:ℝ)*(2:ℝ)^P.card*(1/8:ℝ)^(2*(n+1))*Q ≤
        E*(t1*((V:ℝ)*(1/8:ℝ)^(2*(n+1))*Q)) := by
      have hx := mul_le_mul_of_nonneg_left hh
        (show 0≤A*(V:ℝ)*(2:ℝ)^P.card*(1/8:ℝ)^(2*(n+1))*Q by positivity)
      dsimp [t1]
      nlinarith only [hx]
    have h2 : A*(V:ℝ)*(2*D/Real.cos (1/2)*Real.exp (-(V:ℝ)))*Q =
        E*(t2*(Real.exp (-(V:ℝ))*Q)) := by
      dsimp [D,t2]; field_simp [hvp.ne'] <;> ring
    dsimp [B]
    nlinarith only [h1,h2,hsmall]
  have hex' : E-A*(V:ℝ)*B*Q<2*D*(∑ z∈W,max ((xiDivisor (normalizedNativeXi ξK) z:ℝ)-(xiDivisor (normalizedNativeXi ξL) z:ℝ)) 0) := hex
  have hex2 : E/2 < 2*D*(∑ z∈W,max ((xiDivisor (normalizedNativeXi ξK) z:ℝ)-(xiDivisor (normalizedNativeXi ξL) z:ℝ)) 0) := by linarith
  have hcount' : (V:ℝ)/(4*K0) < (∑ z∈W,max ((xiDivisor (normalizedNativeXi ξK) z:ℝ)-(xiDivisor (normalizedNativeXi ξL) z:ℝ)) 0) := by
    apply (div_lt_iff₀ (by positivity : 0<4*K0)).2
    dsimp [D] at hex2
    by_contra! hbad
    have hbad' := mul_le_mul_of_nonneg_right hbad hE.le
    have h := (lt_div_iff₀ hvp).mp (show E/2 < (2*K0*E*(∑ z∈W,max ((xiDivisor (normalizedNativeXi ξK) z:ℝ)-(xiDivisor (normalizedNativeXi ξL) z:ℝ)) 0))/V by
      convert hex2 using 1 <;> ring)
    nlinarith only [h,hbad']
  refine ⟨W,?_,?_⟩
  · intro z hz
    exact (hW z hz).trans_le (by nlinarith only [hvhi])
  · apply le_trans _ hcount'.le
    apply (le_div_iff₀ (by positivity : 0<4*K0)).2
    field_simp [hK0.ne']
    nlinarith only [hvlo]

#print axioms native_loglog_excess_from_menu
end Nightfall.V21.Dedekind

```
