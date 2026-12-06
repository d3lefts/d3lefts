import GSPQuantumRAC
import GSPEntropyConverse

namespace Nightfall.GSP.QuantumRAC
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
open Nightfall.GSP.Fano

noncomputable section

theorem binary_fano_identity (q : ℕ) (hq : 2≤q) (s : ℝ) :
    binaryRelativeEntropy s (1/(q:ℝ))=Real.log q-fanoTerm q (1-s) := by
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by omega)
  have hq1 : (q:ℝ)-1≠0 := by
    have h : (2:ℝ)≤q := by exact_mod_cast hq
    linarith
  have hR : 1-1/(q:ℝ)=((q:ℝ)-1)/q := by field_simp <;> ring
  have hA : s*Real.log (s/(1/(q:ℝ)))=s*Real.log s+s*Real.log q := by
    by_cases h : s=0
    · simp [h]
    · rw [Real.log_div h (div_ne_zero one_ne_zero hq0),Real.log_div one_ne_zero hq0,Real.log_one]
      ring
  have hB : (1-s)*Real.log ((1-s)/(((q:ℝ)-1)/q))=
      (1-s)*Real.log (1-s)-(1-s)*Real.log ((q:ℝ)-1)+(1-s)*Real.log q := by
    by_cases h : 1-s=0
    · simp [h]
    · rw [Real.log_div h (div_ne_zero hq1 hq0),Real.log_div hq1 hq0]
      ring
  unfold binaryRelativeEntropy fanoTerm binaryEntropy
  rw [hR,hA,hB,Nat.cast_sub (show 1≤q by omega)]
  rw [show 1-(1-s)=s by ring]
  simp only [Nat.cast_one,Real.negMulLog]
  ring

/-- A normalized positive matrix is an actual density operator. -/
structure Density (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℂ
  psd : mat.PosSemidef
  tr : mat.trace=1

def ent {d : ℕ} (ρ : Density d) : ℝ :=
  vonNeumannEntropy ρ.mat ρ.psd.isHermitian

theorem ent_nonneg {d : ℕ} (ρ : Density d) : 0≤ent ρ :=
  vonNeumannEntropy_nonneg_of_posSemidef_trace_one ρ.psd ρ.tr

def avgDensity {A : Type} [Fintype A] [Nonempty A] {d : ℕ}
    (ρ : A → Density d) : Density d where
  mat := (Fintype.card A:ℂ)⁻¹ • ∑ a,(ρ a).mat
  psd := by
    apply (Matrix.posSemidef_sum Finset.univ (fun i _=>(ρ i).psd)).smul
    apply inv_nonneg.mpr
    exact Complex.nonneg_iff.mpr (by simp)
  tr := by
    have hq : (Fintype.card A:ℂ)≠0 := by exact_mod_cast (Fintype.card_ne_zero)
    rw [Matrix.trace_smul,Matrix.trace_sum]
    simp only [Density.tr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,smul_eq_mul]
    exact inv_mul_cancel₀ hq

theorem avgDensity_sum {A : Type} [Fintype A] [Nonempty A] {d : ℕ}
    (ρ : A → Density d) :
    ∑ a,(ρ a).mat=(Fintype.card A:ℂ) • (avgDensity ρ).mat := by
  have hq : (Fintype.card A:ℂ)≠0 := by exact_mod_cast (Fintype.card_ne_zero)
  change _=(Fintype.card A:ℂ) • ((Fintype.card A:ℂ)⁻¹ • ∑ a,(ρ a).mat)
  rw [smul_smul,mul_inv_cancel₀ hq,one_smul]

/-- Actual q-ary POVM, with the complement of every effect positive. -/
structure Measurement (A : Type) [Fintype A] (d : ℕ) where
  effect : A → Matrix (Fin d) (Fin d) ℂ
  psd : ∀ a,(effect a).PosSemidef
  complement : ∀ a,(1-effect a).PosSemidef
  total : ∑ a,effect a=1

def born {A : Type} [Fintype A] {d : ℕ}
    (ρ : Density d) (E : Measurement A d) (a : A) : ℝ :=
  (ρ.mat*E.effect a).trace.re

theorem born_mem {A : Type} [Fintype A] {d : ℕ}
    (ρ : Density d) (E : Measurement A d) (a : A) :
    born ρ E a∈Set.Icc (0:ℝ) 1 := by
  constructor
  · exact (Complex.nonneg_iff.mp (ρ.psd.trace_mul_nonneg (E.psd a))).1
  · have h := (Complex.nonneg_iff.mp (ρ.psd.trace_mul_nonneg (E.complement a))).1
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,ρ.tr,Complex.one_re] at h
    exact sub_nonneg.mp h

def avgReal {A : Type} [Fintype A] (x : A → ℝ) : ℝ :=
  (∑ a,x a)/Fintype.card A

theorem avgReal_mem {A : Type} [Fintype A] [Nonempty A] (x : A → ℝ)
    (h : ∀ a,x a∈Set.Icc (0:ℝ) 1) :
    avgReal x∈Set.Icc (0:ℝ) 1 := by
  have hq : 0<(Fintype.card A:ℝ) := by positivity
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _=>(h i).1) hq.le
  · apply (div_le_iff₀ hq).2
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun i _=>(h i).2)

theorem avgReal_sub {A : Type} [Fintype A] (x y : A → ℝ) :
    avgReal (fun i=>x i-y i)=avgReal x-avgReal y := by
  simp [avgReal,Finset.sum_sub_distrib,sub_div]

theorem avgReal_const {A : Type} [Fintype A] [Nonempty A] (c : ℝ) :
    avgReal (fun _ : A=>c)=c := by
  have hq : (Fintype.card A:ℝ)≠0 := by positivity
  simp [avgReal,Finset.sum_const,nsmul_eq_mul,mul_div_cancel_left₀,hq]

theorem avgReal_one_sub {A : Type} [Fintype A] [Nonempty A] (x : A → ℝ) :
    avgReal (fun i=>1-x i)=1-avgReal x := by
  rw [avgReal_sub,avgReal_const]

theorem avgReal_sum {A I : Type} [Fintype A] [Fintype I] (x : A → I → ℝ) :
    avgReal (fun a=>∑ i,x a i)=∑ i,avgReal (fun a=>x a i) := by
  unfold avgReal
  rw [Finset.sum_comm,Finset.sum_div]

theorem uniform_fano_jensen {A : Type} [Fintype A] [Nonempty A] (q : ℕ)
    (x : A → ℝ) (hx : ∀ a,x a∈Set.Icc (0:ℝ) 1) :
    avgReal (fun a=>fanoTerm q (x a))≤fanoTerm q (avgReal x) := by
  have hq : 0<(Fintype.card A:ℝ) := by positivity
  have hw : ∑ _a : A,(Fintype.card A:ℝ)⁻¹=1 := by
    simp [Finset.sum_const,nsmul_eq_mul,hq.ne']
  have h := (fano_concave q).le_map_sum
    (t := (Finset.univ : Finset A)) (w := fun _=>(Fintype.card A:ℝ)⁻¹) (p := x)
    (fun _ _=>inv_nonneg.mpr hq.le) hw (fun i _=>hx i)
  simp only [smul_eq_mul,←Finset.mul_sum] at h
  simpa [avgReal,div_eq_mul_inv,mul_comm] using h

theorem letter_fano {A : Type} [Fintype A] [Nonempty A] {d : ℕ}
    (hq : 2≤Fintype.card A) (ρ : A → Density d) (E : Measurement A d) :
    Real.log (Fintype.card A)-fanoTerm (Fintype.card A) (1-avgReal (fun a=>born (ρ a) E a))
      ≤ ent (avgDensity ρ)-avgReal (fun a=>ent (ρ a)) := by
  have h := quantum_letter hq (fun a=>(ρ a).mat) (avgDensity ρ).mat
    (fun a=>(ρ a).psd) (fun a=>(ρ a).tr) (avgDensity ρ).psd (avgDensity ρ).tr
    (avgDensity_sum ρ) E.effect E.psd E.complement E.total
  dsimp only at h
  rw [binary_fano_identity _ hq] at h
  exact h

/-- A full q-ary finite product code as a recursively indexed family of
actual density matrices. Branch indices are the independent source symbols.
All measurements are selected after initialization; no intermediate copies
or successive measurements on a retained quantum state are assumed. -/
inductive CodeTree (A : Type) (d : ℕ) : ℕ → Type where
  | leaf : Density d → CodeTree A d 0
  | branch {n : ℕ} : (A → CodeTree A d n) → CodeTree A d (n+1)

namespace CodeTree
variable {A : Type} [Fintype A] [Nonempty A] {d : ℕ}

def root : {n : ℕ} → CodeTree A d n → Density d
  | 0,.leaf ρ=>ρ
  | _+1,.branch f=>avgDensity (fun a=>root (f a))

def meanEntropy : {n : ℕ} → CodeTree A d n → ℝ
  | 0,.leaf ρ=>ent ρ
  | _+1,.branch f=>avgReal (fun a=>meanEntropy (f a))

def success : {n : ℕ} → CodeTree A d n → (Fin n → Measurement A d) → Fin n → ℝ
  | 0,.leaf _,_,i=>Fin.elim0 i
  | _+1,.branch f,E,i=>Fin.cases
      (avgReal (fun a=>born (root (f a)) (E 0) a))
      (fun j=>avgReal (fun a=>success (f a) (fun k=>E k.succ) j)) i

theorem meanEntropy_nonneg {n : ℕ} (T : CodeTree A d n) :
    0 ≤ meanEntropy T := by
  induction T with
  | leaf ρ=>exact ent_nonneg ρ
  | branch f ih=>
    exact div_nonneg (Finset.sum_nonneg fun i _=>ih i) (by positivity)

theorem success_mem {n : ℕ} (T : CodeTree A d n)
    (E : Fin n → Measurement A d) (i : Fin n) :
    success T E i∈Set.Icc (0:ℝ) 1 := by
  induction T with
  | leaf ρ=>exact Fin.elim0 i
  | branch f ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact avgReal_mem _ (fun a=>born_mem _ _ _)
    · exact avgReal_mem _ (fun a=>ih a _ j)

/-- The entropy-gain ledger telescopes along the independent symbol tree.
This is the random-access lower bound; it does not assume a Holevo or
conditional-entropy capacity inequality. -/
theorem entropy_ledger (hq : 2≤Fintype.card A) {n : ℕ}
    (T : CodeTree A d n) (E : Fin n → Measurement A d) :
    (∑ i,(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) (1-success T E i)))
      ≤ ent (root T)-meanEntropy T := by
  induction T with
  | leaf ρ=>simp [root,meanEntropy]
  | @branch n f ih=>
    let q := Fintype.card A
    let C := Real.log q
    let s := fun a (i : Fin n)=>success (f a) (fun k=>E k.succ) i
    let b := fun a=>ent (root (f a))
    let m := fun a=>meanEntropy (f a)
    have hhead := letter_fano hq (fun a=>root (f a)) (E 0)
    have htail : avgReal (fun a=>∑ i,(C-fanoTerm q (1-s a i)))≤avgReal b-avgReal m := by
      rw [←avgReal_sub]
      unfold avgReal
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum fun a _=>ih a (fun k=>E k.succ)
    rw [avgReal_sum] at htail
    have hcoord (i : Fin n) :
        C-fanoTerm q (1-avgReal (fun a=>s a i))≤
          avgReal (fun a=>C-fanoTerm q (1-s a i)) := by
      have hj := uniform_fano_jensen q (fun a=>1-s a i) (fun a=>by
        have hh := success_mem (f a) (fun k=>E k.succ) i
        exact ⟨sub_nonneg.mpr hh.2,by linarith [hh.1]⟩)
      rw [avgReal_one_sub] at hj
      rw [avgReal_sub,avgReal_const]
      linarith
    have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _=>hcoord i)
    have hcombined := ht.trans htail
    change C-fanoTerm q (1-avgReal (fun a=>born (root (f a)) (E 0) a))≤
      ent (avgDensity (fun a=>root (f a)))-avgReal b at hhead
    rw [Fin.sum_univ_succ]
    change (C-fanoTerm q (1-avgReal (fun a=>born (root (f a)) (E 0) a)))+
      (∑ i,(C-fanoTerm q (1-avgReal (fun a=>s a i))))≤
        ent (avgDensity (fun a=>root (f a)))-avgReal m
    linarith

theorem quantum_access_bound (hq : 2≤Fintype.card A) (hd : 0<d) {n : ℕ}
    (T : CodeTree A d n) (E : Fin n → Measurement A d) (ε : ℝ)
    (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,1-success T E i≤ε) :
    (n:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε)≤Real.log d := by
  have h := entropy_ledger hq T E
  have hmono (i : Fin n) :
      fanoTerm (Fintype.card A) (1-success T E i)≤fanoTerm (Fintype.card A) ε := by
    apply fano_monotone_before_uniform _ hq _ _ _ (herr i) hε
    exact sub_nonneg.mpr (success_mem T E i).2
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _=>hmono i)
  have hroot : ent (root T)≤Real.log d :=
    vonNeumannEntropy_le_log_dim ⟨(root T).psd,(root T).tr⟩ hd
  have hmean := meanEntropy_nonneg T
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h hs
  nlinarith

/-- Every conventional product-indexed encoding defines such a tree,
without changing the Hilbert dimension or discarding any source word. -/
def ofEncoding : (n : ℕ) → ((Fin n → A) → Density d) → CodeTree A d n
  | 0,ρ=>.leaf (ρ Fin.elim0)
  | n+1,ρ=>.branch (fun a=>ofEncoding n (fun u=>ρ (Fin.cons a u)))

end CodeTree

theorem avgReal_cons {A : Type} [Fintype A] [Nonempty A] (n : ℕ)
    (f : (Fin (n+1) → A) → ℝ) :
    avgReal f=avgReal (fun a : A=>avgReal (fun u : Fin n → A=>f (Fin.cons a u))) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1)=>A)
  have hcard : Fintype.card (Fin (n+1) → A)=Fintype.card A*Fintype.card (Fin n → A) := by
    rw [←Fintype.card_congr e,Fintype.card_prod]
  have hsum : (∑ u,f u)=∑ a : A,∑ u : Fin n → A,f (Fin.cons a u) := by
    rw [←Equiv.sum_comp e f,Fintype.sum_prod_type]
    rfl
  unfold avgReal
  rw [hsum,hcard,Nat.cast_mul,←Finset.sum_div,div_div]
  congr 1
  ring

theorem born_avgDensity {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    {d : ℕ} (ρ : A → Density d) (E : Measurement B d) (a : B) :
    born (avgDensity ρ) E a=avgReal (fun j=>born (ρ j) E a) := by
  have hq : 0<(Fintype.card A:ℝ) := by positivity
  have h := congrArg (fun X : Matrix (Fin d) (Fin d) ℂ=>(X*E.effect a).trace.re)
    (avgDensity_sum ρ)
  have h' : (∑ i,born (ρ i) E a)=(Fintype.card A:ℝ)*born (avgDensity ρ) E a := by
    simpa [born,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum,Matrix.smul_mul,
      Matrix.trace_smul,smul_eq_mul,Complex.mul_re] using h
  unfold avgReal
  rw [h',mul_div_cancel_left₀ _ hq.ne']

namespace CodeTree

theorem root_born_ofEncoding {A : Type} [Fintype A] [Nonempty A] {B : Type}
    [Fintype B] {d : ℕ} (n : ℕ) (ρ : (Fin n → A) → Density d)
    (E : Measurement B d) (a : B) :
    born (root (ofEncoding n ρ)) E a=avgReal (fun u=>born (ρ u) E a) := by
  induction n with
  | zero=>
    haveI : Unique (Fin 0 → A) := ⟨⟨Fin.elim0⟩,fun f => funext (fun i => Fin.elim0 i)⟩
    simp [root,ofEncoding,avgReal]
    congr 2
    exact Subsingleton.elim _ _
  | succ n ih=>
    simp only [ofEncoding,root,born_avgDensity]
    simp_rw [ih]
    exact (avgReal_cons n (fun u=>born (ρ u) E a)).symm

theorem success_ofEncoding {A : Type} [Fintype A] [Nonempty A] {d : ℕ}
    (n : ℕ) (ρ : (Fin n → A) → Density d) (E : Fin n → Measurement A d)
    (i : Fin n) :
    success (ofEncoding n ρ) E i=avgReal (fun u=>born (ρ u) (E i) (u i)) := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [ofEncoding,success,Fin.cases_zero]
      simp_rw [root_born_ofEncoding]
      rw [avgReal_cons n]
      simp
    · simp only [ofEncoding,success,Fin.cases_succ]
      simp_rw [ih]
      rw [avgReal_cons n]
      simp

end CodeTree

/-- The literal product-indexed quantum random-access bound. Errors
are uniform averages of actual Born probabilities for each selected
coordinate measurement on the same encoding task. -/
theorem quantum_product_access {A : Type} [Fintype A] [Nonempty A]
    (hq : 2≤Fintype.card A) {d n : ℕ} (hd : 0<d)
    (ρ : (Fin n → A) → Density d) (E : Fin n → Measurement A d) (ε : ℝ)
    (hε : ε≤1-(Fintype.card A:ℝ)⁻¹)
    (herr : ∀ i,1-avgReal (fun u=>born (ρ u) (E i) (u i))≤ε) :
    (n:ℝ)*(Real.log (Fintype.card A)-fanoTerm (Fintype.card A) ε)≤Real.log d := by
  apply CodeTree.quantum_access_bound hq hd (CodeTree.ofEncoding n ρ) E ε hε
  intro i
  rw [CodeTree.success_ofEncoding]
  exact herr i

end
end Nightfall.GSP.QuantumRAC
