import AdaptiveSpectralRestorationV4Simulation
import AdaptiveSpectralRestorationCorollaries

/-! Local representations and transcript grafting, with the actual original
query tree and a Fourier coefficient construction for the pulled-back polynomial. -/
set_option maxHeartbeats 15000000
set_option maxRecDepth 15000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem indicator_support_word (w : Word ι) : indicator (support w)=w := by
  ext i
  by_cases h : w i=0
  · simp [indicator,mem_support,h]
  · simp [indicator,mem_support,h,nonzero_eq_one _ h]

theorem character_commute (v w : Word ι) : character v w=character w v := by
  unfold character
  congr 1
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dual_gram_identity (x y : Word ι) :
    (∑ S : Finset ι,uniformMass ι y*character (indicator S) y*character (indicator S) x)=
      if y=x then 1 else 0 := by
  classical
  let e : Finset ι ≃ Word ι := Equiv.ofBijective indicator
    ⟨indicator_injective,fun w => ⟨support w,indicator_support_word w⟩⟩
  have he := Equiv.sum_comp e
    (fun w : Word ι => uniformMass ι w*character y w*character x w)
  calc
    _ = ∑ S : Finset ι,uniformMass ι (e S)*character y (e S)*character x (e S) := by
      apply Finset.sum_congr rfl
      intro S _
      change uniformMass ι y*character (indicator S) y*character (indicator S) x=
        uniformMass ι (indicator S)*character y (indicator S)*character x (indicator S)
      rw [character_commute (indicator S) y,character_commute (indicator S) x]
      rfl
    _ = gram (uniformMass ι) y x := he
    _ = _ := by
      by_cases h : y=x
      · subst y
        rw [if_pos rfl,gram_diag,uniformMass_sum]
      · rw [if_neg h]
        have hn : support y ≠ support x := by
          intro hh
          exact h (by rw [← indicator_support_word y,← indicator_support_word x,hh])
        have hh := uniform_gram_orthogonal (support y) (support x) hn
        rwa [indicator_support_word,indicator_support_word] at hh

noncomputable def functionCoeff (f : Word ι → ℝ) : Coeff ι :=
  fun S => ∑ x,uniformMass ι x*f x*character (indicator S) x

theorem functionCoeff_eval (f : Word ι → ℝ) (x : Word ι) :
    poly (functionCoeff f) x=f x := by
  classical
  unfold poly functionCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y,f y*(∑ S : Finset ι,uniformMass ι y*character (indicator S) y*character (indicator S) x) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring
    _ = f x := by
      simp only [dual_gram_identity]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [hy]
      · simp

theorem pullback_character_local (Phi : Word κ → Word ι)
    (B : ι → Finset κ)
    (hlocal : ∀ i z z', (∀ j ∈ B i,z j=z' j) → Phi z i=Phi z' i)
    (S : Finset ι) :
    LocalOn (S.biUnion B) (fun z => character (indicator S) (Phi z)) := by
  intro z z' h
  change character (indicator S) (Phi z)=character (indicator S) (Phi z')
  unfold character
  congr 1
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · rw [hlocal i z z' (fun j hj => h j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩))]
  · simp [indicator,hi]

theorem pullback_degree_bound (Phi : Word κ → Word ι)
    (B : ι → Finset κ) (b d : ℕ)
    (hcard : ∀ i,(B i).card ≤ b)
    (hlocal : ∀ i z z', (∀ j ∈ B i,z j=z' j) → Phi z i=Phi z' i)
    (a : Coeff ι) (hd : degreeLE a d) :
    degreeLE (functionCoeff (fun z => poly a (Phi z))) (b*d) := by
  classical
  intro U hU
  have he : functionCoeff (fun z => poly a (Phi z)) U=
      ∑ S : Finset ι,a S*(∑ z,uniformMass κ z*character (indicator S) (Phi z)*character (indicator U) z) := by
    unfold functionCoeff poly
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [he]
  apply Finset.sum_eq_zero
  intro S _
  by_cases hs : d < S.card
  · simp [hd S hs]
  have hsize : (S.biUnion B).card ≤ b*d := by
    calc
      _ ≤ ∑ i∈S,(B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i∈S,b := Finset.sum_le_sum fun i _ => hcard i
      _ = b*S.card := by simp [Nat.mul_comm]
      _ ≤ b*d := Nat.mul_le_mul_left _ (Nat.le_of_not_gt hs)
  have hz := local_moment_zero (S.biUnion B) U
    (fun z => character (indicator S) (Phi z))
    (pullback_character_local Phi B hlocal S) (hsize.trans_lt hU)
  have hz' : (∑ z,uniformMass κ z*character (indicator S) (Phi z)*character (indicator U) z)=0 := by
    calc
      _ = uniformMass κ 0*(∑ z,character (indicator S) (Phi z)*character (indicator U) z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        unfold uniformMass
        ring
      _ = 0 := by rw [hz,mul_zero]
  rw [hz',mul_zero]

def graftTree (k : ℝ → QueryTree ι) : QueryTree ι → QueryTree ι
  | .leaf v => k v
  | .node i b => .node i (fun v => graftTree k (b v))

theorem graft_eval (k : ℝ → QueryTree ι) (T : QueryTree ι) (x : Word ι) :
    (graftTree k T).eval x=(k (T.eval x)).eval x := by
  induction T with
  | leaf v => rfl
  | node i b ih => exact ih (x i)

theorem graft_queries (k : ℝ → QueryTree ι) (T : QueryTree ι) (x : Word ι) :
    (graftTree k T).queries x=T.queries x+(k (T.eval x)).queries x := by
  induction T with
  | leaf v => simp [graftTree,QueryTree.queries,QueryTree.eval]
  | node i b ih =>
    simp only [graftTree,QueryTree.queries,QueryTree.eval,ih]
    omega

noncomputable def decodeBit (v : ℝ) : K := if v=0 then 0 else 1

noncomputable def recoveredWord (R : κ → QueryTree ι) (x : Word ι) : Word κ :=
  fun j => decodeBit ((R j).eval x)

noncomputable def compileLatent (R : κ → QueryTree ι) : QueryTree κ → QueryTree ι
  | .leaf v => .leaf v
  | .node j b => graftTree (fun v => compileLatent R (b (decodeBit v))) (R j)

theorem compileLatent_eval (R : κ → QueryTree ι) (T : QueryTree κ) (x : Word ι) :
    (compileLatent R T).eval x=T.eval (recoveredWord R x) := by
  induction T with
  | leaf v => rfl
  | node j b ih =>
    rw [compileLatent,graft_eval]
    exact ih (decodeBit ((R j).eval x))

theorem compileLatent_queries (R : κ → QueryTree ι) (T : QueryTree κ) (x : Word ι)
    (r : ℕ) (hR : ∀ j,(R j).queries x ≤ r) :
    (compileLatent R T).queries x ≤ r*T.queries (recoveredWord R x) := by
  induction T with
  | leaf v => simp [compileLatent,QueryTree.queries]
  | node j b ih =>
    rw [compileLatent,graft_queries]
    change (R j).queries x+(compileLatent R (b (decodeBit ((R j).eval x)))).queries x ≤
      r*((b (decodeBit ((R j).eval x))).queries (recoveredWord R x)+1)
    rw [Nat.mul_succ]
    have h := ih (decodeBit ((R j).eval x))
    have hj := hR j
    omega

noncomputable def fullReadTree (a : Coeff ι) : QueryTree ι :=
  readList 0 (fun x => .leaf (poly a x)) (univ : Finset ι).toList

theorem fullReadTree_spec (a : Coeff ι) (x : Word ι) :
    (fullReadTree a).queries x=Fintype.card ι ∧ (fullReadTree a).eval x=poly a x := by
  have h : fillList x 0 (univ : Finset ι).toList=x := by
    ext i
    simp [fillList_apply]
  unfold fullReadTree
  rw [readList_queries,readList_eval,h]
  simp [QueryTree.queries,QueryTree.eval]

/-- Compile an actual latent tree into original-bit access, with no free
latent query and a full-read fallback for the min(n,rQ) cap. -/
theorem representation_compile
    (Phi : Word κ → Word ι) (Omega : Set (Word κ))
    (a : Coeff ι) (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (T : QueryTree κ) (Q r : ℕ)
    (hT : ∀ z,T.queries z ≤ Q ∧ 0 ≤ T.eval z ∧ T.eval z ≤ 1)
    (R : κ → QueryTree ι) (hR : ∀ j x,(R j).queries x ≤ r)
    (hdecode : ∀ z∈Omega,recoveredWord R (Phi z)=z) :
    ∃ U : QueryTree ι,
      (∀ x,U.queries x ≤ min (Fintype.card ι) (r*Q) ∧ 0 ≤ U.eval x ∧ U.eval x ≤ 1) ∧
      ∀ z∈Omega,(poly a (Phi z)-U.eval (Phi z))^2 ≤ (poly a (Phi z)-T.eval z)^2 := by
  by_cases h : r*Q ≤ Fintype.card ι
  · refine ⟨compileLatent R T,?_,?_⟩
    · intro x
      rw [min_eq_right h,compileLatent_eval]
      exact ⟨(compileLatent_queries R T x r (fun j => hR j x)).trans
        (Nat.mul_le_mul_left _ (hT _).1),(hT _).2⟩
    · intro z hz
      rw [compileLatent_eval,hdecode z hz]
  · refine ⟨fullReadTree a,?_,?_⟩
    · intro x
      rw [min_eq_left (by omega),(fullReadTree_spec a x).1,(fullReadTree_spec a x).2]
      exact ⟨le_refl _,hb x⟩
    · intro z _
      rw [(fullReadTree_spec a (Phi z)).2,sub_self]
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sq_nonneg _

noncomputable def pushMass (Phi : Word κ → Word ι) (p : Word κ → ℝ) (x : Word ι) : ℝ :=
  ∑ z,if Phi z=x then p z else 0

theorem pushMass_expectation (Phi : Word κ → Word ι) (p : Word κ → ℝ)
    (g : Word ι → ℝ) :
    (∑ x,pushMass Phi p x*g x)=∑ z,p z*g (Phi z) := by
  classical
  unfold pushMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (Phi z)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

theorem representation_hybrid_error
    (Phi : Word κ → Word ι) (Omega : Set (Word κ))
    (B : ι → Finset κ) (b d d' m r : ℕ)
    (hcard : ∀ i,(B i).card ≤ b)
    (hlocal : ∀ i z z', (∀ j ∈ B i,z j=z' j) → Phi z i=Phi z' i)
    (a : Coeff ι) (hd : degreeLE a d) (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (hdeg' : b*d ≤ d') (hd' : 2 ≤ d') (hm : 1 ≤ m)
    (C : Submodule K (Word κ)) (S : Finset κ)
    (a0 alpha c tau : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha) (htau : 0 < tau)
    (hlaw : InfluenceLaw κ d' a0 alpha)
    (hc1 : (2*d'-2:ℕ) ≤ c) (hc2 : (d'*(m+1):ℕ) ≤ c*(m:ℝ))
    (hmode : WeightedMode d' m c)
    (R : κ → QueryTree ι) (hR : ∀ j x,(R j).queries x ≤ r)
    (hdecode : ∀ z∈Omega,recoveredWord R (Phi z)=z) :
    let t := ⌈(((riskFactor d':ℝ)/tau)^(alpha-1)-((d':ℝ)/4)^(-(alpha-1)))/
      ((alpha-1)*(a0/(d':ℝ)^alpha))⌉₊
    let q := min (Fintype.card κ) (S.card+residualProfile (annihilator C) S c t)
    ∃ U : QueryTree ι,
      (∀ x,U.queries x ≤ min (Fintype.card ι) (r*q) ∧ 0 ≤ U.eval x ∧ U.eval x ≤ 1) ∧
      ∀ p : Word κ → ℝ,(∀ z,0 ≤ p z) → (∑ z,p z)=1 → invariantMass C p →
        (∀ z,z∉Omega → p z=0) →
        (∑ x,pushMass Phi p x*(poly a x-U.eval x)^2) ≤ tau := by
  classical
  dsimp only
  let a' := functionCoeff (fun z => poly a (Phi z))
  let t := ⌈(((riskFactor d':ℝ)/tau)^(alpha-1)-((d':ℝ)/4)^(-(alpha-1)))/
    ((alpha-1)*(a0/(d':ℝ)^alpha))⌉₊
  let q := min (Fintype.card κ) (S.card+residualProfile (annihilator C) S c t)
  have hdeg : degreeLE a' d' := by
    intro U hU
    exact pullback_degree_bound Phi B b d hcard hlocal a hd U (hdeg'.trans_lt hU)
  have hrange (z : Word κ) : 0 ≤ poly a' z ∧ poly a' z ≤ 1 := by
    rw [show poly a' z=poly a (Phi z) from functionCoeff_eval _ _]
    exact hb _
  obtain ⟨T,hT,hRisk⟩ := fixed_mode_hybrid_error C a' d' m hd' hm hdeg hrange
    a0 alpha c tau ha0 halpha htau hlaw hc1 hc2 hmode
  have hTq (z : Word κ) : T.queries z ≤ q ∧ 0 ≤ T.eval z ∧ T.eval z ≤ 1 :=
    ⟨le_min (hT z).2.1 ((hT z).1 S),(hT z).2.2⟩
  obtain ⟨U,hU,hcompare⟩ := representation_compile Phi Omega a hb T q r hTq R hR hdecode
  refine ⟨U,hU,?_⟩
  intro p hp0 hp1 hpC hsupport
  rw [pushMass_expectation]
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) (hRisk p hp0 hp1 hpC)
  rw [show poly a' z=poly a (Phi z) from functionCoeff_eval _ _]
  by_cases hz : z∈Omega
  · exact mul_le_mul_of_nonneg_left (hcompare z hz) (hp0 z)
  · simp [hsupport z hz]

/-- Source-oblivious grafting. Distinct transcripts can be encoded by
distinct real-valued leaves of the preliminary tree. Local risk is
expressed on unnormalized masses, so no division at a zero-mass leaf. -/
theorem posterior_graft_error (P : QueryTree ι) (subtree : ℝ → QueryTree ι)
    (a : Coeff ι) (h q : ℕ) (p : Word ι → ℝ) (tau : ℝ → ℝ)
    (hP : ∀ x,P.queries x ≤ h)
    (hsub : ∀ x,(subtree (P.eval x)).queries x ≤ q ∧
      0 ≤ (subtree (P.eval x)).eval x ∧ (subtree (P.eval x)).eval x ≤ 1)
    (hlocal : ∀ v∈(univ : Finset (Word ι)).image P.eval,
      (∑ x,if P.eval x=v then p x*(poly a x-(subtree v).eval x)^2 else 0) ≤
        tau v*(∑ x,if P.eval x=v then p x else 0)) :
    (∀ x,(graftTree subtree P).queries x ≤ h+q ∧
      0 ≤ (graftTree subtree P).eval x ∧ (graftTree subtree P).eval x ≤ 1) ∧
    (∑ x,p x*(poly a x-(graftTree subtree P).eval x)^2) ≤
      ∑ v∈(univ : Finset (Word ι)).image P.eval,tau v*(∑ x,if P.eval x=v then p x else 0) := by
  classical
  refine ⟨?_,?_⟩
  · intro x
    rw [graft_queries,graft_eval]
    exact ⟨Nat.add_le_add (hP x) (hsub x).1,(hsub x).2⟩
  have he : (∑ x,p x*(poly a x-(graftTree subtree P).eval x)^2)=
      ∑ v∈(univ : Finset (Word ι)).image P.eval,
        ∑ x,if P.eval x=v then p x*(poly a x-(subtree v).eval x)^2 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [graft_eval,Finset.sum_eq_single (P.eval x)]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · intro hn
      exact False.elim (hn (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩))
  rw [he]
  exact Finset.sum_le_sum hlocal

set_option pp.fullNames true
#print axioms functionCoeff_eval
#print axioms pullback_degree_bound
#print axioms representation_compile
#print axioms representation_hybrid_error
#print axioms posterior_graft_error
end Nightfall.AdaptiveSpectralRestoration
