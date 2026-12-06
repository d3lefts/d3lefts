import QICLean.Entropy.Relative.EffectRelativeEntropy
import QICLean.Entropy.VonNeumann.Entropy
import GSPFano

namespace Nightfall.GSP.QuantumRAC
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix InformationTheory

noncomputable section

/-- Finite log-sum with zero reference cells handled by support inclusion. -/
theorem log_sum {A : Type} [Fintype A] (x y : A → ℝ)
    (hx : ∀ a,0≤x a) (hy : ∀ a,0≤y a)
    (hs : ∀ a,y a=0 → x a=0) (hY : 0<∑ a,y a) :
    (∑ a,x a)*Real.log ((∑ a,x a)/(∑ a,y a)) ≤
      ∑ a,x a*Real.log (x a/y a) := by
  classical
  let X := ∑ a,x a
  let Y := ∑ a,y a
  have hY0 : Y≠0 := ne_of_gt hY
  let w := fun a=>y a/Y
  let z := fun a=>x a/y a
  have hw : ∑ a,w a=1 := by
    unfold w
    rw [←Finset.sum_div]
    exact div_self hY0
  have hmul (a : A) : y a*z a=x a := by
    by_cases h : y a=0
    · simp [z,h,hs a h]
    · dsimp [z]
      field_simp
  have hwz : (∑ a,w a*z a)=X/Y := by
    unfold w X
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    calc
      y a/Y*z a=(y a*z a)/Y := by ring
      _=x a/Y := by rw [hmul]
  have hj := convexOn_klFun.map_sum_le (t := (Finset.univ : Finset A))
    (w := w) (p := z)
    (fun a _=>div_nonneg (hy a) hY.le) hw
    (fun a _=>div_nonneg (hx a) (hy a))
  simp only [smul_eq_mul] at hj
  rw [hwz] at hj
  have hs' : Y*klFun (X/Y)≤∑ a,y a*klFun (z a) := by
    calc
      _ ≤ Y*(∑ a,w a*klFun (z a)) :=
        mul_le_mul_of_nonneg_left hj hY.le
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        dsimp [w]
        field_simp
  have ht (a : A) :
      y a*klFun (z a)=x a*Real.log (x a/y a)+y a-x a := by
    calc
      _ = (y a*z a)*Real.log (z a)+y a-y a*z a := by rw [klFun_apply]; ring
      _ = _ := by rw [hmul]; rfl
  have hXY : Y*(X/Y)=X := by field_simp
  have hleft : Y*klFun (X/Y)=X*Real.log (X/Y)+Y-X := by
    calc
      _ = (Y*(X/Y))*Real.log (X/Y)+Y-Y*(X/Y) := by rw [klFun_apply]; ring
      _ = _ := by rw [hXY]
  rw [hleft] at hs'
  simp_rw [ht] at hs'
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hs'
  change X*Real.log (X/Y)≤_
  change X*Real.log (X/Y)+Y-X≤(∑ a,x a*Real.log (x a/y a))+Y-X at hs'
  linarith

/-- Binary data processing averaged over a uniform q-letter ensemble.
The totalized logarithms are used only with the explicit support conditions. -/
theorem binary_ensemble {A : Type} [Fintype A]
    (hq : 2≤Fintype.card A) (a b : A → ℝ)
    (ha : ∀ i,a i∈Set.Icc (0:ℝ) 1)
    (hb : ∀ i,b i∈Set.Icc (0:ℝ) 1)
    (hB : ∑ i,b i=1)
    (h0 : ∀ i,b i=0 → a i=0)
    (h1 : ∀ i,b i=1 → a i=1) :
    let q : ℝ := Fintype.card A
    let s := (∑ i,a i)/q
    q*binaryRelativeEntropy s (1/q)≤∑ i,binaryRelativeEntropy (a i) (b i) := by
  classical
  dsimp only
  let q : ℝ := Fintype.card A
  let S := ∑ i,a i
  have hq2 : 2≤q := by
    change (2:ℝ)≤(Fintype.card A:ℝ)
    exact_mod_cast hq
  have hq0 : q≠0 := by linarith
  have hC : (∑ i,(1-b i))=q-1 := by
    rw [Finset.sum_sub_distrib,hB]
    simp [q]
  have hD : (∑ i,(1-a i))=q-S := by
    rw [Finset.sum_sub_distrib]
    simp [q,S]
  have hL := log_sum a b (fun i=>(ha i).1) (fun i=>(hb i).1) h0 (by rw [hB]; norm_num)
  have hR := log_sum (fun i=>1-a i) (fun i=>1-b i)
    (fun i=>sub_nonneg.mpr (ha i).2) (fun i=>sub_nonneg.mpr (hb i).2)
    (fun i h=>sub_eq_zero.mpr ((h1 i (by linarith)).symm)) (by rw [hC]; linarith)
  rw [hB] at hL
  rw [hC,hD] at hR
  change S*Real.log (S/1)≤_ at hL
  have hratio : (S/q)/(1/q)=S := by field_simp
  have hratio' : (1-S/q)/(1-1/q)=(q-S)/(q-1) := by
    have hq1 : q-1≠0 := by linarith
    field_simp
    <;> ring
  change q*binaryRelativeEntropy (S/q) (1/q)≤_
  unfold binaryRelativeEntropy
  rw [hratio,hratio']
  rw [Finset.sum_add_distrib]
  rw [div_one] at hL
  have hscale : q*(S/q*Real.log S+(1-S/q)*Real.log ((q-S)/(q-1))) =
      S*Real.log S+(q-S)*Real.log ((q-S)/(q-1)) := by
    field_simp
    <;> ring
  rw [hscale]
  linarith

/-- The one-letter ensemble entropy gain is derived from actual density
matrices and POVM effects, with no entropy or data-processing premise.
The averaged correct probability is the Born probability of the code. -/
theorem quantum_letter {A : Type} [Fintype A] {d : ℕ}
    (hq : 2≤Fintype.card A)
    (ρ : A→Matrix (Fin d) (Fin d) ℂ) (σ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ∀ a,(ρ a).PosSemidef) (hρ1 : ∀ a,(ρ a).trace=1)
    (hσ : σ.PosSemidef) (hσ1 : σ.trace=1)
    (havg : ∑ a,ρ a=(Fintype.card A:ℂ) • σ)
    (E : A→Matrix (Fin d) (Fin d) ℂ)
    (hE : ∀ a,(E a).PosSemidef) (hE1 : ∀ a,(1-E a).PosSemidef)
    (hEs : ∑ a,E a=1) :
    let q : ℝ := Fintype.card A
    let success := (∑ a,(ρ a*E a).trace.re)/q
    binaryRelativeEntropy success (1/q) ≤
      vonNeumannEntropy σ hσ.isHermitian -
        (∑ a,vonNeumannEntropy (ρ a) (hρ a).isHermitian)/q := by
  classical
  dsimp only
  let q : ℝ := Fintype.card A
  have hq2 : 2≤q := by
    change (2:ℝ)≤(Fintype.card A:ℝ)
    exact_mod_cast hq
  have hq0 : 0<q := by linarith
  let a := fun i=>(ρ i*E i).trace.re
  let b := fun i=>(σ*E i).trace.re
  have hpos {R O : Matrix (Fin d) (Fin d) ℂ}
      (hR : R.PosSemidef) (hR1 : R.trace=1)
      (hO : O.PosSemidef) (hO1 : (1-O).PosSemidef) :
      (R*O).trace.re∈Set.Icc (0:ℝ) 1 := by
    constructor
    · exact (Complex.nonneg_iff.mp (hR.trace_mul_nonneg hO)).1
    · have h := (Complex.nonneg_iff.mp (hR.trace_mul_nonneg hO1)).1
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,hR1,Complex.one_re] at h
      linarith
  have ha : ∀ i,a i∈Set.Icc (0:ℝ) 1 := fun i=>hpos (hρ i) (hρ1 i) (hE i) (hE1 i)
  have hb : ∀ i,b i∈Set.Icc (0:ℝ) 1 := fun i=>hpos hσ hσ1 (hE i) (hE1 i)
  have hlin (O : Matrix (Fin d) (Fin d) ℂ) :
      (∑ i,(ρ i*O).trace.re)=q*(σ*O).trace.re := by
    have h := congrArg (fun X : Matrix (Fin d) (Fin d) ℂ=>(X*O).trace.re) havg
    simpa [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum,Matrix.smul_mul,
      Matrix.trace_smul,smul_eq_mul,Complex.mul_re,q] using h
  have hB : ∑ i,b i=1 := by
    unfold b
    rw [←Complex.re_sum,←Matrix.trace_sum,←Finset.mul_sum,hEs,Matrix.mul_one,hσ1]
    rfl
  have h0 (i : A) (hi : b i=0) : a i=0 := by
    have h := hlin (E i)
    change (∑ j,(ρ j*E i).trace.re)=q*b i at h
    rw [hi,mul_zero] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _=>(hpos (hρ j) (hρ1 j) (hE i) (hE1 i)).1)).mp h i (Finset.mem_univ i)
  have h1 (i : A) (hi : b i=1) : a i=1 := by
    have hb0 : (σ*(1-E i)).trace.re=0 := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,hσ1,Complex.one_re]
      change 1-b i=0
      rw [hi,sub_self]
    have h := hlin (1-E i)
    rw [hb0,mul_zero] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _=>(Complex.nonneg_iff.mp ((hρ j).trace_mul_nonneg (hE1 i))).1)).mp h i (Finset.mem_univ i)
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,hρ1,Complex.one_re] at hz
    change 1-a i=0 at hz
    linarith
  have hsupport (i : A) (v : Fin d→ℂ) (hv : σ *ᵥ v=0) : ρ i *ᵥ v=0 := by
    have hs : (∑ j,ρ j) *ᵥ v=0 := by rw [havg,Matrix.smul_mulVec,hv,smul_zero]
    exact Matrix.PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero hρ hs i
  have hdpi (i : A) : binaryRelativeEntropy (a i) (b i)≤quantumRelativeEntropy (ρ i) σ :=
    binaryRelativeEntropy_le_quantumRelativeEntropy (hE i) (hE1 i) (hρ i) (hρ1 i)
      hσ hσ1 (hsupport i)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun i _=>hdpi i)
  have hclass := binary_ensemble hq a b ha hb hB h0 h1
  dsimp only at hclass
  change q*binaryRelativeEntropy ((∑ i,a i)/q) (1/q)≤_ at hclass
  have hgain : (∑ i,quantumRelativeEntropy (ρ i) σ)=
      q*vonNeumannEntropy σ hσ.isHermitian -
        ∑ i,vonNeumannEntropy (ρ i) (hρ i).isHermitian := by
    simp_rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log (hρ _).isHermitian]
    rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,hlin]
    have hS := vonNeumannEntropy_eq_neg_trace_mul_log hσ.isHermitian
    rw [hS]
    ring
  rw [hgain] at hsum
  change binaryRelativeEntropy ((∑ i,a i)/q) (1/q)≤_
  have h := hclass.trans hsum
  -- Divide the entropy ledger by the positive alphabet size.
  have h' : binaryRelativeEntropy ((∑ i,a i)/q) (1/q)≤
      (q*vonNeumannEntropy σ hσ.isHermitian - ∑ i,vonNeumannEntropy (ρ i) (hρ i).isHermitian)/q :=
    (le_div_iff₀ hq0).2 (by simpa [mul_comm] using h)
  rw [sub_div,mul_div_cancel_left₀ _ hq0.ne'] at h'
  exact h'
end

end Nightfall.GSP.QuantumRAC
