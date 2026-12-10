import GSPConditional

namespace Nightfall.GSP.Fano

open Finset Real Nightfall.GEv6
open scoped BigOperators

section Entropy

variable {T : Type} [Fintype T]

theorem mass_le_one (p : T → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (x : T) : p x≤1 := by
  rw [←hp1]
  exact Finset.single_le_sum (fun y _ => hp y) (mem_univ x)

theorem entropy_nonnegative (p : T → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) :
    0≤entropy p := by
  unfold entropy
  apply Finset.sum_nonneg
  intro x hx
  exact Real.negMulLog_nonneg (hp x) (mass_le_one p hp hp1 x)

theorem entropy_support_le (p : T → ℝ) (S : Finset T)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (hs : ∀ x,x∉S → p x=0) :
    entropy p≤Real.log S.card := by
  classical
  have ht : (∑ x∈S,p x)=1 := by
    rw [←hp1]
    exact Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hs x hx)
  have hn : 0<S.card := by
    by_contra! h
    have he : S=∅ := Finset.card_eq_zero.mp (by omega)
    simp [he] at ht
  have hN : 0<(S.card:ℝ) := by exact_mod_cast hn
  have hc : ConcaveOn ℝ (Set.Ici (0:ℝ)) Real.negMulLog := concaveOn_negMulLog
  have hw : ∑ x∈S,((S.card:ℝ)⁻¹)=1 := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hN.ne']
  have hm : ∀ x ∈ S, p x ∈ Set.Ici (0:ℝ) := fun x _ => hp x
  have h := hc.le_map_sum (t := S) (w := fun _ => (S.card:ℝ)⁻¹)
    (p := p) (fun x _ => inv_nonneg.mpr hN.le) hw hm
  simp only [smul_eq_mul,←Finset.mul_sum,ht,mul_one] at h
  have hsum : entropy p=∑ x∈S,negMulLog (p x) := by
    unfold entropy
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x hx hnot
    simp [hs x hnot]
  rw [hsum]
  have he : Real.negMulLog ((S.card:ℝ)⁻¹) =
      (S.card:ℝ)⁻¹*Real.log S.card := by
    unfold Real.negMulLog
    rw [Real.log_inv]
    ring
  rw [he] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr hN)

theorem entropy_card_le (p : T → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) :
    entropy p≤Real.log (Fintype.card T) := by
  classical
  simpa using entropy_support_le p Finset.univ hp hp1 (by simp)

theorem entropy_mixture_concave {W : Type} [Fintype W]
    (w : W → ℝ) (p : W → T → ℝ) (hw : ∀ z,0≤w z)
    (hw1 : ∑ z,w z=1) (hp : ∀ z x,0≤p z x) :
    (∑ z,w z*entropy (p z))≤entropy (mixture w p) := by
  classical
  unfold entropy mixture
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  have hc : ConcaveOn ℝ (Set.Ici (0:ℝ)) Real.negMulLog := concaveOn_negMulLog
  have hm : ∀ z ∈ (Finset.univ : Finset W), p z x ∈ Set.Ici (0:ℝ) := fun z _ => hp z x
  exact hc.le_map_sum (t := Finset.univ) (fun z _ => hw z) hw1 hm

noncomputable def binaryEntropy (e : ℝ) : ℝ :=
  negMulLog e+negMulLog (1-e)

noncomputable def fanoTerm (q : ℕ) (e : ℝ) : ℝ :=
  binaryEntropy e+e*Real.log (q-1:ℕ)

theorem entropy_concentrated (p : T → ℝ) (a : T)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (hs : ∀ x,x≠a → p x=0) :
    entropy p=0 := by
  classical
  apply le_antisymm
  · simpa using entropy_support_le p {a} hp hp1 (by simpa using hs)
  · exact entropy_nonnegative p hp hp1

/-- One-symbol Fano inequality with a fixed guess, in nats. The error
cell is explicitly restricted to q-1 possibilities. -/
theorem fano_one (p : T → ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (a : T) :
    entropy p≤fanoTerm (Fintype.card T) (1-p a) := by
  classical
  let e : T → Bool := fun x => decide (x≠a)
  have hm0 : sliceMass e p false=p a := by
    unfold sliceMass e
    simp
  have hm1 : sliceMass e p true=1-p a := by
    have h := slice_mass_total e p
    rw [hp1,Fintype.sum_bool,hm0] at h
    linarith
  have hE : entropy (sliceMass e p)=binaryEntropy (1-p a) := by
    unfold entropy binaryEntropy
    rw [Fintype.sum_bool,hm0,hm1]
    ring_nf
  have hzero : sliceMass e p false*entropy (conditionalMass e p false)=0 := by
    by_cases hz : sliceMass e p false=0
    · simp [hz]
    · have h := entropy_concentrated (conditionalMass e p false) a
        (conditional_nonneg e p hp false) (conditional_total e p false hz)
        (by intro x hx; simp [conditionalMass,e,hx])
      rw [h,mul_zero]
  have herror : sliceMass e p true*entropy (conditionalMass e p true)≤
      (1-p a)*Real.log (Fintype.card T-1:ℕ) := by
    by_cases hz : sliceMass e p true=0
    · rw [←hm1,hz]
      simp
    · have h := entropy_support_le (conditionalMass e p true) (univ.erase a)
        (conditional_nonneg e p hp true) (conditional_total e p true hz)
        (by
          intro x hx
          have he : x=a := by simpa using hx
          subst x
          simp [conditionalMass,e])
      have hcard : (univ.erase a).card=Fintype.card T-1 := by simp
      rw [hcard] at h
      rw [←hm1]
      exact mul_le_mul_of_nonneg_left h (slice_nonneg e p hp true)
  rw [entropy_coarsening e p hp,hE,Fintype.sum_bool,hzero,add_zero]
  unfold fanoTerm
  linarith

/-- Binary entropy concavity, followed by addition of the linear
q-ary error term. It holds on the entire probability interval. -/
theorem fano_concave (q : ℕ) : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fanoTerm q) := by
  have hc : ConcaveOn ℝ (Set.Ici (0:ℝ)) Real.negMulLog := concaveOn_negMulLog
  constructor
  · exact convex_Icc _ _
  · intro x hx y hy a b ha hb hab
    have hx0 : x∈Set.Ici (0:ℝ) := hx.1
    have hy0 : y∈Set.Ici (0:ℝ) := hy.1
    have hx1 : 1-x∈Set.Ici (0:ℝ) := sub_nonneg.mpr hx.2
    have hy1 : 1-y∈Set.Ici (0:ℝ) := sub_nonneg.mpr hy.2
    have h1 := hc.2 hx0 hy0 ha hb hab
    have h2 := hc.2 hx1 hy1 ha hb hab
    simp only [smul_eq_mul] at *
    have he : a*(1-x)+b*(1-y)=1-(a*x+b*y) := by linarith
    rw [he] at h2
    unfold fanoTerm binaryEntropy
    nlinarith

end Entropy

section Conditional

variable {T M : Type} [Fintype T] [Fintype M] [DecidableEq M]

/-- Conditional Fano for a genuinely joint finite distribution, with
an arbitrary decoder and the actual average error. No worst-case
posterior error assumption is made. -/
theorem fano_conditional (p : T×M → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    [DecidableEq T] (guess : M → T) :
    (∑ m,sliceMass Prod.snd p m *
      entropy (sliceMass Prod.fst (conditionalMass Prod.snd p m)))≤
    fanoTerm (Fintype.card T)
      (∑ m,sliceMass Prod.snd p m *
        (1-sliceMass Prod.fst (conditionalMass Prod.snd p m) (guess m))) := by
  classical
  let w := sliceMass Prod.snd p
  let Q : M → T → ℝ := fun m => sliceMass Prod.fst (conditionalMass Prod.snd p m)
  let E : M → ℝ := fun m => if w m=0 then 0 else 1-Q m (guess m)
  have hw0 : ∀ m,0≤w m := slice_nonneg Prod.snd p hp
  have hw1 : ∑ m,w m=1 := (slice_mass_total Prod.snd p).trans hp1
  have hQ0 : ∀ m x,0≤Q m x :=
    fun m => slice_nonneg Prod.fst _ (conditional_nonneg Prod.snd p hp m)
  have hQ1 : ∀ m,w m≠0 → ∑ x,Q m x=1 := by
    intro m hm
    exact (slice_mass_total Prod.fst _).trans (conditional_total Prod.snd p m hm)
  have hE : ∀ m,E m∈Set.Icc (0:ℝ) 1 := by
    intro m
    by_cases hm : w m=0
    · simp [E,hm]
    · simp only [E,hm,if_false,Set.mem_Icc]
      exact ⟨sub_nonneg.mpr (mass_le_one (Q m) (hQ0 m) (hQ1 m hm) _),
        by linarith [hQ0 m (guess m)]⟩
  have hrow : ∀ m,w m*entropy (Q m)≤w m*fanoTerm (Fintype.card T) (E m) := by
    intro m
    by_cases hm : w m=0
    · simp [hm]
    · exact mul_le_mul_of_nonneg_left
        (by simpa [E,hm] using fano_one (Q m) (hQ0 m) (hQ1 m hm) (guess m))
        (hw0 m)
  have hm : ∀ m ∈ (Finset.univ : Finset M), E m ∈ Set.Icc (0:ℝ) 1 := fun m _ => hE m
  have hJ := (fano_concave (Fintype.card T)).le_map_sum (t := Finset.univ)
    (fun m _ => hw0 m) hw1 hm
  have he : ∑ m,w m*E m=∑ m,w m*(1-Q m (guess m)) := by
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hz : w m=0 <;> simp [E,hz]
  simp only [smul_eq_mul] at hJ
  rw [he] at hJ
  exact (Finset.sum_le_sum (fun m _ => hrow m)).trans hJ

/-- The exact information-capacity inequality used by the classical
random-access argument. This is a joint-distribution identity, not an
assumption that the message is a deterministic function of the source. -/
theorem message_capacity (p : T×M → ℝ)
    (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) [DecidableEq T] :
    entropy (sliceMass Prod.fst p) -
      (∑ m,sliceMass Prod.snd p m *
        entropy (sliceMass Prod.fst (conditionalMass Prod.snd p m)))≤
      Real.log (Fintype.card M) := by
  classical
  -- For each fixed message, projection to the source is injective
  -- on the conditional support. The conditional source entropy equals
  -- the conditional joint entropy by the coarsening formula.
  have hproj : ∀ m,entropy (conditionalMass Prod.snd p m)=
      entropy (sliceMass Prod.fst (conditionalMass Prod.snd p m)) := by
    intro m
    let q := conditionalMass Prod.snd p m
    rw [entropy_coarsening Prod.fst q (conditional_nonneg Prod.snd p hp m)]
    have hrow : ∀ t,sliceMass Prod.fst q t*entropy (conditionalMass Prod.fst q t)=0 := by
      intro t
      by_cases hz : sliceMass Prod.fst q t=0
      · simp [hz]
      · have hh := entropy_concentrated (conditionalMass Prod.fst q t) (t,m)
          (conditional_nonneg Prod.fst q (conditional_nonneg Prod.snd p hp m) t)
          (conditional_total Prod.fst q t hz) (by
            rintro ⟨u,v⟩ h
            have he : u≠t ∨ v≠m := by
              by_contra! h'
              exact h (Prod.ext h'.1 h'.2)
            rcases he with he|he
            · simp [conditionalMass,he]
            · simp [conditionalMass,q,he])
        rw [hh,mul_zero]
    simp_rw [hrow]
    simp [q]
  have h1 := entropy_coarsening Prod.fst p hp
  have h2 := entropy_coarsening Prod.snd p hp
  simp_rw [hproj] at h2
  have hn : 0≤∑ t,sliceMass Prod.fst p t *
      entropy (conditionalMass Prod.fst p t) := by
    apply Finset.sum_nonneg
    intro t ht
    by_cases hz : sliceMass Prod.fst p t=0
    · simp [hz]
    · exact mul_nonneg (slice_nonneg Prod.fst p hp t)
        (entropy_nonnegative _ (conditional_nonneg Prod.fst p hp t)
          (conditional_total Prod.fst p t hz))
  have hcap := entropy_card_le (sliceMass Prod.snd p) (slice_nonneg Prod.snd p hp)
    ((slice_mass_total Prod.snd p).trans hp1)
  linarith

end Conditional

/-- Arithmetic end of the q-ary random-access bound. The preceding
classical lemmas supply capacity and per-coordinate conditional Fano.
For the quantum application the corresponding capacity and conditional
subadditivity require actual cq Holevo/SSA theorems, not replacement
axioms for the manuscript. -/
theorem random_access_arithmetic {r : ℕ} (q : ℕ) (ε cap H : ℝ)
    (h : Fin r → ℝ)
    (hcap : r*Real.log q-H≤cap)
    (hsub : H≤∑ i,h i)
    (hfano : ∀ i,h i≤fanoTerm q ε) :
    (r:ℝ)*(Real.log q-fanoTerm q ε)≤cap := by
  have hs : (∑ i,h i)≤(r:ℝ)*fanoTerm q ε := by
    calc
      _ ≤ ∑ _ : Fin r,fanoTerm q ε := Finset.sum_le_sum (fun i _ => hfano i)
      _ = _ := by simp
  nlinarith

end Nightfall.GSP.Fano
