import GSPFano
import GSPProductKernel
import GSPAffineInformation

namespace Nightfall.GSP.Fano

open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation
open scoped BigOperators

section RelativeEntropy
variable {T : Type} [Fintype T]

/-- Finite relative entropy nonnegativity including zero source masses.
The inequality is proved pointwise using log(t) ≤ t-1, not assumed
as an extra information-theoretic axiom. -/
theorem relative_entropy_nonnegative (p q : T → ℝ)
    (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x)
    (hp1 : ∑ x,p x=1) (hq1 : ∑ x,q x=1)
    (hs : ∀ x,0<p x → 0<q x) :
    0≤∑ x,p x*Real.log (p x/q x) := by
  have hpoint (x : T) : p x-q x≤p x*Real.log (p x/q x) := by
    by_cases hz : p x=0
    · simp [hz,hq x]
    · have hpx : 0<p x := lt_of_le_of_ne (hp x) (Ne.symm hz)
      have hqx := hs x hpx
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqx hpx)
      have hmul := mul_le_mul_of_nonneg_left hlog hpx.le
      have hratio : p x/q x=(q x/p x)⁻¹ := by field_simp
      rw [hratio,Real.log_inv]
      have he : p x*(q x/p x-1)=q x-p x := by
        field_simp [hz] <;> ring
      rw [he] at hmul
      linarith
  have h := Finset.sum_le_sum (fun x (_ : x∈Finset.univ) => hpoint x)
  rw [Finset.sum_sub_distrib,hp1,hq1,sub_self] at h
  exact h

end RelativeEntropy

section Subadditivity
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

noncomputable def marginal (p : Plant X → ℝ) (i : I) : X i → ℝ :=
  sliceMass (fun x : Plant X => x i) p

/-- Entropy subadditivity for arbitrary finite heterogeneous tuples.
The comparison distribution is the product of the actual marginals. -/
theorem entropy_subadditivity (p : Plant X → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) :
    entropy p≤∑ i,entropy (marginal p i) := by
  classical
  let q := prodMass (marginal p)
  have hm0 : ∀ i a,0 ≤ marginal p i a := fun i => slice_nonneg _ _ hp
  have hm1 : ∀ i,∑ a,marginal p i a=1 := fun i => (slice_mass_total _ _).trans hp1
  have hq0 : ∀ x,0≤q x := fun x => Finset.prod_nonneg (fun i _ => hm0 i (x i))
  have hq1 : ∑ x,q x=1 := by
    change (∑ x,prodMass (marginal p) x)=1
    rw [prodMass_sum]
    simp [hm1]
  have hmpos (x : Plant X) (hx : 0<p x) (i : I) : 0 < marginal p i (x i) := by
    apply hx.trans_le
    unfold marginal sliceMass
    have h := Finset.single_le_sum
      (f := fun y : Plant X => if y i=x i then p y else 0)
      (fun y _ => by split_ifs <;> simp [hp]) (Finset.mem_univ x)
    simpa using h
  have hqpos : ∀ x,0<p x → 0<q x := fun x hx =>
    Finset.prod_pos (fun i _ => hmpos x hx i)
  have hkl := relative_entropy_nonnegative p q hp hq0 hp1 hq1 hqpos
  have hterm (x : Plant X) :
      p x*Real.log (p x/q x)=
      p x*Real.log (p x)-∑ i,p x*Real.log (marginal p i (x i)) := by
    by_cases hz : p x=0
    · simp [hz]
    · have hpos : 0<p x := lt_of_le_of_ne (hp x) (Ne.symm hz)
      have hlog : Real.log (q x)=∑ i,Real.log (marginal p i (x i)) := by
        change Real.log (∏ i,marginal p i (x i))=∑ i,Real.log (marginal p i (x i))
        exact Real.log_prod (fun i _ => (hmpos x hpos i).ne')
      rw [Real.log_div hz (hqpos x hpos).ne',mul_sub,hlog,Finset.mul_sum]
  simp_rw [hterm] at hkl
  rw [Finset.sum_sub_distrib,Finset.sum_comm] at hkl
  have hcross (i : I) :
      (∑ x : Plant X,p x*Real.log (marginal p i (x i))) =
      ∑ a,marginal p i a*Real.log (marginal p i a) := by
    symm
    exact ProductKernel.push_expectation (fun x : Plant X => x i) p
      (fun a => Real.log (marginal p i a))
  simp_rw [hcross] at hkl
  unfold entropy Real.negMulLog
  simp only [neg_mul,Finset.sum_neg_distrib]
  linarith

end Subadditivity

/-- The Fano term is the entropy of a distribution with one distinguished
symbol of mass 1-e and q-1 equally weighted error symbols. This
supplies its maximum at the uniform error without differential calculus. -/
theorem fano_term_entropy (q : ℕ) (hq : 2≤q) (e : ℝ)
    (he : 0≤e) (he' : e≤1) :
    fanoTerm q e=entropy (fun i : Fin q => if i.val=0 then 1-e else e/(q-1:ℕ)) := by
  classical
  let z : Fin q := ⟨0,by omega⟩
  let n : ℝ := (q-1:ℕ)
  have hn : 0<n := by dsimp [n]; exact_mod_cast (show 0<q-1 by omega)
  have hsum : (∑ i : Fin q,Real.negMulLog (if i.val=0 then 1-e else e/n)) =
      Real.negMulLog (1-e)+n*Real.negMulLog (e/n) := by
    rw [←Finset.add_sum_erase Finset.univ (fun i : Fin q =>
      Real.negMulLog (if i.val=0 then 1-e else e/n)) (Finset.mem_univ z)]
    have hrest : (∑ i∈(Finset.univ : Finset (Fin q)).erase z,
      Real.negMulLog (if i.val=0 then 1-e else e/n)) =
      (∑ _i∈(Finset.univ : Finset (Fin q)).erase z,Real.negMulLog (e/n)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn' : i.val≠0 := by
        intro h
        exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [hn']
    rw [hrest,Finset.sum_const,nsmul_eq_mul]
    simp [z,n]
  unfold fanoTerm binaryEntropy entropy
  change _=(∑ i : Fin q,Real.negMulLog (if i.val=0 then 1-e else e/n))
  rw [hsum]
  by_cases hz : e=0
  · simp [hz]
  · unfold Real.negMulLog
    rw [Real.log_div hz hn.ne']
    dsimp [n] at *
    field_simp [hn.ne']
    ring

theorem fano_term_le_log (q : ℕ) (hq : 2≤q) (e : ℝ)
    (he : 0≤e) (he' : e≤1) :
    fanoTerm q e≤Real.log q := by
  rw [fano_term_entropy q hq e he he']
  have hn : 0<((q-1:ℕ):ℝ) := by exact_mod_cast (show 0<q-1 by omega)
  have h := entropy_card_le (fun i : Fin q => if i.val=0 then 1-e else e/(q-1:ℕ))
    (by intro i; split_ifs <;> positivity) (by
      classical
      let z : Fin q := ⟨0,by omega⟩
      rw [←Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
      have hrest : (∑ i∈(Finset.univ : Finset (Fin q)).erase z,
        if i.val=0 then 1-e else e/(q-1:ℕ)) =
        ∑ _i∈(Finset.univ : Finset (Fin q)).erase z,e/(q-1:ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h' : i.val≠0 := by
          intro h
          exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [h']
      rw [hrest,Finset.sum_const,nsmul_eq_mul]
      simp [z]
      field_simp [hn.ne']
      ring)
  simpa using h

theorem fano_uniform_error (q : ℕ) (hq : 2≤q) :
    fanoTerm q (1-(q:ℝ)⁻¹)=Real.log q := by
  have hq0 : 0<(q:ℝ) := by positivity
  have hn : 0<((q-1:ℕ):ℝ) := by exact_mod_cast (show 0<q-1 by omega)
  rw [fano_term_entropy q hq _ (by
    have h := inv_le_one_of_one_le₀ (show (1:ℝ)≤q by exact_mod_cast (show 1≤q by omega))
    linarith) (sub_le_self _ (inv_nonneg.mpr hq0.le))]
  have he : (fun i : Fin q => if i.val=0 then 1-(1-(q:ℝ)⁻¹)
    else (1-(q:ℝ)⁻¹)/(q-1:ℕ))=uniform (Fin q) := by
    funext i
    by_cases hi : i.val=0
    · simp [hi,uniform]
    · simp [hi,uniform]
      rw [Nat.cast_sub (by omega : 1≤q)]
      have hn' : (q:ℝ)-1 ≠ 0 := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1≤q)]
        exact hn.ne'
      field_simp [hq0.ne',hn'] <;> ring
  letI : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  rw [he,uniform_entropy]
  simp

/-- Fano monotonicity only on the required interval [0,1-1/q].
Concavity and the established uniform maximum prove the order. -/
theorem fano_monotone_before_uniform (q : ℕ) (hq : 2≤q)
    (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤1-(q:ℝ)⁻¹) :
    fanoTerm q a≤fanoTerm q b := by
  let c := 1-(q:ℝ)⁻¹
  have hc1 : c≤1 := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg q))
  have hc0 : a≤c := hab.trans hb
  by_cases he : a=c
  · have hb' : b=a := by linarith
    rw [hb']
  · have hd : 0<c-a := sub_pos.mpr (lt_of_le_of_ne hc0 he)
    let t := (b-a)/(c-a)
    have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr hab) hd.le
    have ht1 : t≤1 := (div_le_iff₀ hd).mpr (by linarith)
    have hcomb : (1-t)*a+t*c=b := by
      unfold t
      field_simp [hd.ne']
      ring
    have hJ := (fano_concave q).2
      (show a∈Set.Icc (0:ℝ) 1 from ⟨ha,hc0.trans hc1⟩)
      (show c∈Set.Icc (0:ℝ) 1 from ⟨ha.trans hc0,hc1⟩)
      (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1)
    simp only [smul_eq_mul,hcomb] at hJ
    have hmax : fanoTerm q a≤fanoTerm q c := by
      rw [show c=1-(q:ℝ)⁻¹ from rfl,fano_uniform_error q hq]
      exact fano_term_le_log q hq a ha (hc0.trans hc1)
    nlinarith

/-- The classical random-access converse at the entropy-ledger level.
All entropy inequalities used here now have finite-distribution
proofs in this project. The remaining network bridge identifies the
basis experiments and their averaged error probabilities. -/
theorem random_access_bound (q r : ℕ) (hq : 2≤q)
    (ε : ℝ) (hε : 0≤ε) (hε' : ε≤1-(q:ℝ)⁻¹)
    (cap H : ℝ) (h δ : Fin r → ℝ)
    (hcap : (r:ℝ)*Real.log q-H≤cap)
    (hsub : H≤∑ i,h i)
    (hδ : ∀ i,0≤δ i ∧ δ i≤ε)
    (hf : ∀ i,h i≤fanoTerm q (δ i)) :
    (r:ℝ)*(Real.log q-fanoTerm q ε)≤cap := by
  apply random_access_arithmetic q ε cap H h hcap hsub
  intro i
  exact (hf i).trans (fano_monotone_before_uniform q hq _ _ (hδ i).1 (hδ i).2 hε')

end Nightfall.GSP.Fano
