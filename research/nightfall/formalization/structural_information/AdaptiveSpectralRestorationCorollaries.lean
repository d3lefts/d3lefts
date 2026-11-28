import AdaptiveSpectralRestorationWeighted

/-! Quadratic graph cycle specialization and bounded-loss distribution transfer.
The parent weighted theorem is imported unchanged. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quadratic_density_error (C : Submodule K (Word ι)) (a : Coeff ι)
    (hd : degreeLE a 2) (hb : ∀ x, 0 ≤ poly a x ∧ poly a x ≤ 1)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2) (tau : ℝ) (htau : 0 < tau)
    (hdensity : ∀ A : Finset ι, (dualRank (annihilator C) A:ℝ) ≤ (1/3:ℝ)*A.card) :
    ∃ T : QueryTree ι,
      (∀ x, T.queries x ≤ 6*⌈210.84/tau⌉₊ ∧
        T.queries x ≤ Fintype.card ι ∧ 0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → (∑ x,p x)=1 →
        invariantMass C p → (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  let t := ⌈(210.84:ℝ)/tau⌉₊
  obtain ⟨T,hT,hR⟩ := adaptive_spectral_restoration_weighted C a 2 4 t
    (by omega) (by omega) hd hb (4/105.42) 2 (5/2) (1/3)
    (by norm_num) (by norm_num) hlaw (by norm_num) (by norm_num)
    (by norm_num [WeightedMode]) (by norm_num) hdensity
  refine ⟨T,?_,?_⟩
  · intro x
    have hx := hT x
    have hq := hx.1
    norm_num at hq
    have hq' : (T.queries x:ℝ) ≤ (6:ℝ)*t := by linarith
    exact ⟨by exact_mod_cast hq', hx.2⟩
  · intro p hp hn hi
    have hr := hR p hp hn hi
    norm_num [riskFactor, Real.rpow_natCast, Real.rpow_neg_one] at hr
    have ht : (210.84:ℝ)/tau ≤ (t:ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ htau).mp ht
    have hpos : 0 < (2:ℝ)+(t:ℝ)/105.42 := by positivity
    have hrate : 2*((2:ℝ)+(t:ℝ)/105.42)⁻¹ ≤ tau := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hpos).2
      rw [div_eq_mul_inv]
      norm_num at *
      nlinarith [hmul, htau]
    exact hr.trans (by
      convert hrate using 1 <;> ring)

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def cutMap (src dst : ι → V) : (V → K) →ₗ[K] Word ι where
  toFun := fun f e => f (src e)-f (dst e)
  map_add' := by intro f g; ext e; simp <;> abel
  map_smul' := by intro c f; ext e; simp <;> ring

def cutCode (src dst : ι → V) : Submodule K (Word ι) :=
  LinearMap.range (cutMap src dst)

def cycleCode (src dst : ι → V) : Submodule K (Word ι) :=
  annihilator (cutCode src dst)

def edgeConnectedSix (src dst : ι → V) : Prop :=
  ∀ f : V → K, (∃ u v, f u ≠ f v) → 6 ≤ (support (cutMap src dst f)).card

/-- The class partition is constructed from the actual restricted labeling
subspace. No graph rank or density assumption is supplied. -/
theorem cut_density_six (src dst : ι → V) (hconn : edgeConnectedSix src dst)
    (A : Finset ι) : (dualRank (cutCode src dst) A:ℝ) ≤ (1/3:ℝ)*A.card := by
  classical
  let D := cutCode src dst
  let W := (supported D A).comap (cutMap src dst)
  let sig : V → (W → K) := fun v f => f.val v
  let cls := (univ : Finset V).image sig
  let J := ↥cls
  let jof : V → J := fun v => ⟨sig v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  have hsurj : Function.Surjective jof := by
    intro j
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
    exact ⟨v,Subtype.ext hv⟩
  have heq (u v : V) (h : jof u=jof v) (f : W) : f.val u=f.val v :=
    congrFun (congrArg Subtype.val h) f
  have houtside (e : ι) (he : e ∉ A) : jof (src e)=jof (dst e) := by
    apply Subtype.ext
    funext f
    have hz : cutMap src dst f.val ∈ supported D A := f.property
    exact sub_eq_zero.mp (hz.2 e he)
  let L : W →ₗ[K] supported D A :=
    { toFun := fun f => ⟨cutMap src dst f.val,f.property⟩
      map_add' := by intro f g; apply Subtype.ext; exact (cutMap src dst).map_add f.val g.val
      map_smul' := by intro c f; apply Subtype.ext; exact (cutMap src dst).map_smul c f.val }
  have hL : Function.Surjective L := by
    intro z
    obtain ⟨f,hf⟩ := LinearMap.mem_range.mp z.property.1
    have hw : f ∈ W := by
      change cutMap src dst f ∈ supported D A
      rw [hf]
      exact z.property
    exact ⟨⟨f,hw⟩,Subtype.ext hf⟩
  let root : V := Classical.choice inferInstance
  by_cases hone : ∀ v, jof v=jof root
  · have hz : supported D A = ⊥ := by
      apply le_antisymm
      · intro w hw
        obtain ⟨f,hf⟩ := LinearMap.mem_range.mp hw.1
        have hW : f ∈ W := by change cutMap src dst f ∈ supported D A; rwa [hf]
        rw [Submodule.mem_bot,← hf]
        ext e
        change f (src e)-f (dst e)=0
        exact sub_eq_zero.mpr (heq _ _ ((hone _).trans (hone _).symm) ⟨f,hW⟩)
      · exact bot_le
    change (Module.finrank K (supported D A):ℝ) ≤ _
    rw [hz]
    simp
  · let rep : J → V := fun j => (hsurj j).choose
    have hrep (j : J) : jof (rep j)=j := (hsurj j).choose_spec
    let R : W →ₗ[K] (J → K) :=
      { toFun := fun f j => f.val (rep j)
        map_add' := by intro f g; rfl
        map_smul' := by intro c f; rfl }
    have hR : Function.Injective R := by
      intro f g h
      apply Subtype.ext
      funext v
      have hf := heq v (rep (jof v)) (hrep _).symm f
      have hg := heq v (rep (jof v)) (hrep _).symm g
      exact hf.trans ((congrFun h (jof v)).trans hg.symm)
    have hr1 := L.finrank_le_finrank_of_surjective hL
    have hr2 := R.finrank_le_finrank_of_injective hR
    have hrank : dualRank D A ≤ Fintype.card J := by
      unfold dualRank
      exact hr1.trans (by simpa [Module.finrank_pi] using hr2)
    let boundary : J → Finset ι := fun j =>
      univ.filter fun e => (jof (src e)=j ∧ jof (dst e)≠j) ∨
        (jof (dst e)=j ∧ jof (src e)≠j)
    have hboundary (j : J) : 6 ≤ (boundary j).card := by
      let f : V → K := fun v => if jof v=j then 1 else 0
      obtain ⟨v,hv⟩ := hsurj j
      have hex : ∃ u, jof u ≠ j := by
        by_contra hn
        push_neg at hn
        exact hone (fun u => (hn u).trans (hn root).symm)
      obtain ⟨u,hu⟩ := hex
      have hnon : ∃ u v, f u ≠ f v := ⟨v,u,by simp [f,hv,hu]⟩
      have hcut := hconn f hnon
      have hb : support (cutMap src dst f) = boundary j := by
        ext e
        rw [mem_support]
        change f (src e)-f (dst e) ≠ 0 ↔ _
        by_cases h1 : jof (src e)=j <;> by_cases h2 : jof (dst e)=j <;>
          simp [boundary,f,h1,h2]
      rwa [hb] at hcut
    have hsum : (∑ j : J,(boundary j).card) ≤ 2*A.card := by
      have he : (∑ j : J,(boundary j).card) =
          ∑ e : ι,∑ j : J,if e ∈ boundary j then 1 else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        simp
      rw [he]
      have ht (e : ι) : (∑ j : J,if e ∈ boundary j then 1 else 0) ≤
          if e ∈ A then 2 else 0 := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const,smul_eq_mul,mul_one]
        by_cases hea : e ∈ A
        · rw [if_pos hea]
          have hs : (univ.filter (fun j : J => e ∈ boundary j)) ⊆
              ({jof (src e),jof (dst e)} : Finset J) := by
            intro j hj
            have hb := (Finset.mem_filter.mp hj).2
            simp only [boundary,Finset.mem_filter,Finset.mem_univ,true_and] at hb
            rcases hb with h | h <;> simp [h.1.symm]
          exact (Finset.card_le_card hs).trans (by
            calc
              ({jof (src e),jof (dst e)} : Finset J).card ≤
                ({jof (dst e)} : Finset J).card+1 := Finset.card_insert_le _ _
              _ = 2 := by simp)
        · rw [if_neg hea]
          have hz : (univ.filter (fun j : J => e ∈ boundary j))=∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro j hj
            have hb := (Finset.mem_filter.mp hj).2
            simp [boundary,houtside e hea] at hb
          simp [hz]
      calc
        _ ≤ ∑ e : ι,if e ∈ A then 2 else 0 := Finset.sum_le_sum fun e _ => ht e
        _ = 2*A.card := by rw [← Finset.sum_filter]; simp [Nat.mul_comm]
    have hlower : 6*Fintype.card J ≤ ∑ j : J,(boundary j).card := by
      calc
        _ = ∑ _j : J,6 := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hboundary j
    have hnat : 3*dualRank D A ≤ A.card := by omega
    have hreal : (3:ℝ)*(dualRank D A:ℝ) ≤ A.card := by exact_mod_cast hnat
    change (dualRank D A:ℝ) ≤ _
    linarith

theorem quadratic_cycle_error (src dst : ι → V) (hconn : edgeConnectedSix src dst)
    (a : Coeff ι) (hd : degreeLE a 2) (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (hlaw : InfluenceLaw ι 2 (4/105.42) 2) (tau : ℝ) (htau : 0 < tau) :
    ∃ T : QueryTree ι,
      (∀ x, T.queries x ≤ 6*⌈210.84/tau⌉₊ ∧ T.queries x ≤ Fintype.card ι ∧
        0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p : Word ι → ℝ, (∀ x,0 ≤ p x) → (∑ x,p x)=1 →
        invariantMass (cycleCode src dst) p →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau := by
  apply quadratic_density_error (cycleCode src dst) a hd hb hlaw tau htau
  intro A
  unfold cycleCode
  rw [annihilator_involutive]
  exact cut_density_six src dst hconn A
end Graph

/-! Fourier degree by vanishing high-frequency moments; this is the
usual Fourier degree on the full binary cube. -/
def LocalOn (A : Finset ι) (f : Word ι → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ A,x i=y i) → f x=f y

def FourierDegreeLE (f : Word ι → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset ι, d < S.card → ∑ x,f x*character (indicator S) x=0

theorem char_local (S : Finset ι) : LocalOn S (character (indicator S)) := by
  intro x y h
  unfold character
  congr 1
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [h i hi]
  · simp [indicator,hi]

theorem local_mul (A B : Finset ι) (f g : Word ι → ℝ)
    (hf : LocalOn A f) (hg : LocalOn B g) :
    LocalOn (A∪B) (fun x => f x*g x) := by
  intro x y h
  change f x*g x=f y*g y
  rw [hf x y (fun i hi => h i (Finset.mem_union_left _ hi)),
    hg x y (fun i hi => h i (Finset.mem_union_right _ hi))]

theorem local_moment_zero (A S : Finset ι) (f : Word ι → ℝ)
    (hf : LocalOn A f) (hsize : A.card < S.card) :
    ∑ x,f x*character (indicator S) x=0 := by
  classical
  have hn : ¬ S ⊆ A := fun hs => (not_le_of_gt hsize) (Finset.card_le_card hs)
  have hex : ∃ i ∈ S, i ∉ A := by
    by_contra hh
    push_neg at hh
    exact hn hh
  obtain ⟨i,hiS,hiA⟩ := hex
  let z : Word ι := Pi.single i 1
  let e : Word ι ≃ Word ι :=
    { toFun := fun x => x+z
      invFun := fun x => x-z
      left_inv := by intro x; exact add_sub_cancel_right x z
      right_inv := by intro x; exact sub_add_cancel x z }
  have hsign : character (indicator S) z = -1 := by simp [z,char_single_flip,hiS]
  have he := Equiv.sum_comp e (fun x => f x*character (indicator S) x)
  have hsum : (∑ x,f (x+z)*character (indicator S) (x+z)) =
      -(∑ x,f x*character (indicator S) x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hlocal : f (x+z)=f x := hf _ _ (by
      intro j hj
      have hji : j ≠ i := fun hh => hiA (hh ▸ hj)
      simp [z,Pi.single_eq_of_ne hji])
    rw [hlocal,character_translate,hsign]
    ring
  change (∑ x,f (x+z)*character (indicator S) (x+z)) = _ at he
  rw [hsum] at he
  linarith

def treePath (T : QueryTree ι) (x : Word ι) : Finset ι :=
  match T with
  | .leaf _ => ∅
  | .node i b => insert i (treePath (b (x i)) x)

theorem treePath_card (T : QueryTree ι) (x : Word ι) :
    (treePath T x).card ≤ T.queries x := by
  induction T with
  | leaf v => simp [treePath,QueryTree.queries]
  | node i b ih =>
    simp only [treePath,QueryTree.queries]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih (x i)) 1)

theorem treePath_agree (T : QueryTree ι) (x y : Word ι)
    (h : ∀ i ∈ treePath T x,x i=y i) :
    treePath T y=treePath T x ∧ T.eval y=T.eval x := by
  induction T with
  | leaf v => simp [treePath,QueryTree.eval]
  | node i b ih =>
    have hi : x i=y i := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ treePath (b (x i)) x,x j=y j :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hh := ih (x i) hs
    simp only [treePath,QueryTree.eval]
    rw [← hi,hh.1,hh.2] <;> simp

def treeState (T : QueryTree ι) (x : Word ι) : History ι :=
  (treePath T x,recordRead (treePath T x) x)

theorem treeState_agree (T : QueryTree ι) (x y : Word ι)
    (h : ∀ i ∈ treePath T x,x i=y i) :
    treeState T y=treeState T x ∧ T.eval y=T.eval x := by
  have hh := treePath_agree T x y h
  refine ⟨?_,hh.2⟩
  unfold treeState
  rw [hh.1]
  exact Prod.ext rfl ((recordRead_eq_iff _ _ _).2 (fun i hi => (h i hi).symm))

noncomputable def treeCell (T : QueryTree ι) (h : History ι)
    (g : ℝ → ℝ) (x : Word ι) : ℝ :=
  if treeState T x=h then g (T.eval x) else 0

theorem treeCell_local (T : QueryTree ι) (h : History ι) (g : ℝ → ℝ) :
    LocalOn h.1 (treeCell T h g) := by
  intro x y ha
  by_cases hx : treeState T x=h
  · have hA : treePath T x=h.1 := congrArg Prod.fst hx
    have hh := treeState_agree T x y (fun i hi => ha i (hA ▸ hi))
    simp [treeCell,hx,hh.1,hh.2]
  · have hy : treeState T y≠h := by
      intro hy
      have hA : treePath T y=h.1 := congrArg Prod.fst hy
      have hh := treeState_agree T y x (fun i hi => (ha i (hA ▸ hi)).symm)
      exact hx (hh.1.trans hy)
    simp [treeCell,hx,hy]

theorem treeCell_sum (T : QueryTree ι) (g : ℝ → ℝ) (x : Word ι) :
    ∑ h : History ι,treeCell T h g x = g (T.eval x) := by
  classical
  unfold treeCell
  rw [Finset.sum_eq_single (treeState T x)]
  · simp
  · intro h _ hn
    simp [Ne.symm hn]
  · simp

theorem tree_character_moment (T : QueryTree ι) (Q : ℕ)
    (hQ : ∀ x,T.queries x ≤ Q) (g : ℝ → ℝ) (S U : Finset ι)
    (hu : Q+S.card < U.card) :
    ∑ x,(character (indicator S) x*g (T.eval x))*character (indicator U) x=0 := by
  classical
  have he : (∑ x,(character (indicator S) x*g (T.eval x))*character (indicator U) x) =
      ∑ h : History ι,∑ x,(character (indicator S) x*treeCell T h g x)*
        character (indicator U) x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_mul,← Finset.mul_sum,treeCell_sum]
  rw [he]
  apply Finset.sum_eq_zero
  intro h _
  by_cases hh : ∃ x,treeState T x=h
  · obtain ⟨x,hx⟩ := hh
    have hA : h.1.card ≤ Q := by
      rw [← hx]
      exact (treePath_card T x).trans (hQ x)
    have hs : (S∪h.1).card < U.card := by
      have hcard := Finset.card_union_le S h.1
      omega
    exact local_moment_zero _ _ _ (local_mul S h.1 _ _ (char_local S) (treeCell_local T h g)) hs
  · have hn : ∀ x,treeState T x≠h := fun x hx => hh ⟨x,hx⟩
    simp [treeCell,hn]

theorem tree_fourier_degree (T : QueryTree ι) (Q : ℕ)
    (hQ : ∀ x,T.queries x ≤ Q) (g : ℝ → ℝ) :
    FourierDegreeLE (fun x => g (T.eval x)) Q := by
  intro U hu
  have h := tree_character_moment T Q hQ g ∅ U (by simpa using hu)
  simpa [char_zero] using h

theorem poly_square_moment (a : Coeff ι) (d : ℕ) (hd : degreeLE a d)
    (U : Finset ι) (hu : 2*d < U.card) :
    ∑ x,(poly a x)^2*character (indicator U) x=0 := by
  classical
  have he : (∑ x,(poly a x)^2*character (indicator U) x) =
      ∑ S : Finset ι,∑ T : Finset ι,a S*a T*
        (∑ x,(character (indicator S) x*character (indicator T) x)*character (indicator U) x) := by
    simp only [poly,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he]
  apply Finset.sum_eq_zero
  intro S _
  apply Finset.sum_eq_zero
  intro T _
  by_cases hs : d < S.card
  · simp [hd S hs]
  by_cases ht : d < T.card
  · simp [hd T ht]
  have hcard : (S∪T).card < U.card := by
    have h := Finset.card_union_le S T
    omega
  rw [local_moment_zero _ _ _ (local_mul S T _ _ (char_local S) (char_local T)) hcard,mul_zero]

theorem poly_tree_moment (a : Coeff ι) (d : ℕ) (hd : degreeLE a d)
    (T : QueryTree ι) (Q : ℕ) (hQ : ∀ x,T.queries x ≤ Q)
    (U : Finset ι) (hu : d+Q < U.card) :
    ∑ x,(poly a x*T.eval x)*character (indicator U) x=0 := by
  classical
  have he : (∑ x,(poly a x*T.eval x)*character (indicator U) x) =
      ∑ S : Finset ι,a S*(∑ x,(character (indicator S) x*T.eval x)*character (indicator U) x) := by
    simp only [poly,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he]
  apply Finset.sum_eq_zero
  intro S _
  by_cases hs : d < S.card
  · simp [hd S hs]
  have hh := tree_character_moment T Q hQ (fun y => y) S U (by omega)
  rw [hh,mul_zero]

/-- The bounded loss has degree max(2d,d+Q), not 2Q. -/
theorem tree_loss_degree (a : Coeff ι) (d : ℕ) (hd : degreeLE a d)
    (T : QueryTree ι) (Q : ℕ) (hQ : ∀ x,T.queries x ≤ Q) :
    FourierDegreeLE (fun x => (poly a x-T.eval x)^2) (max (2*d) (d+Q)) := by
  intro U hu
  have h1 := poly_square_moment a d hd U (by omega)
  have h2 := poly_tree_moment a d hd T Q hQ U (by omega)
  have h3 := tree_fourier_degree T Q hQ (fun y => y^2) U (by omega)
  have he : (∑ x,(poly a x-T.eval x)^2*character (indicator U) x) =
      (∑ x,(poly a x)^2*character (indicator U) x)-
        2*(∑ x,(poly a x*T.eval x)*character (indicator U) x)+
        ∑ x,(T.eval x)^2*character (indicator U) x := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,h1,h2,h3]
  ring

def BoundedDiscrepancy (p q : Word ι → ℝ) (D : ℕ) (eta : ℝ) : Prop :=
  ∀ g : Word ι → ℝ, FourierDegreeLE g D →
    (∀ x,0 ≤ g x ∧ g x ≤ 1) → |(∑ x,p x*g x)-(∑ x,q x*g x)| ≤ eta

theorem bounded_loss_transfer (p q : Word ι → ℝ) (a : Coeff ι) (d : ℕ)
    (hd : degreeLE a d) (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (T : QueryTree ι) (Q : ℕ) (hQ : ∀ x,T.queries x ≤ Q)
    (hT : ∀ x,0 ≤ T.eval x ∧ T.eval x ≤ 1) (eta tau : ℝ)
    (hdisc : BoundedDiscrepancy p q (max (2*d) (d+Q)) eta)
    (hrisk : (∑ x,q x*(poly a x-T.eval x)^2) ≤ tau) :
    (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau+eta := by
  have h := hdisc _ (tree_loss_degree a d hd T Q hQ) (by
    intro x
    have h1 := hb x
    have h2 := hT x
    have hlo : -1 ≤ poly a x-T.eval x := by linarith [h1.1,h2.2]
    have hhi : poly a x-T.eval x ≤ 1 := by linarith [h1.2,h2.1]
    exact ⟨sq_nonneg _,by nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 1+(poly a x-T.eval x) by linarith)]⟩)
  have hh := (le_abs_self _).trans h
  linarith

theorem restoration_proxy_transfer (C : Submodule K (Word ι)) (a : Coeff ι)
    (d m Q : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) (hdeg : degreeLE a d)
    (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (a0 alpha c rho tau eta : ℝ) (ha0 : 0 < a0) (halpha : 1 < alpha)
    (htau : 0 < tau) (hlaw : InfluenceLaw ι d a0 alpha)
    (hc1 : (2*d-2:ℕ) ≤ c) (hc2 : (d*(m+1):ℕ) ≤ c*(m:ℝ))
    (hmode : WeightedMode d m c) (hslack : c*rho < 1)
    (hdensity : ∀ A : Finset ι,(dualRank (annihilator C) A:ℝ) ≤ rho*A.card)
    (hbudget : (⌈(((riskFactor d:ℝ)/tau)^(alpha-1)-((d:ℝ)/4)^(-(alpha-1)))/
      ((alpha-1)*(a0/(d:ℝ)^alpha))⌉₊:ℝ)/(1-c*rho) ≤ Q) :
    ∃ T : QueryTree ι,(∀ x,T.queries x ≤ Q ∧ T.queries x ≤ Fintype.card ι ∧
        0 ≤ T.eval x ∧ T.eval x ≤ 1) ∧
      ∀ p q : Word ι → ℝ, (∀ x,0 ≤ q x) → (∑ x,q x)=1 →
        invariantMass C q → BoundedDiscrepancy p q (max (2*d) (d+Q)) eta →
        (∑ x,p x*(poly a x-T.eval x)^2) ≤ tau+eta := by
  obtain ⟨T,hT,hRisk⟩ := adaptive_spectral_restoration_weighted_error C a d m hd hm hdeg hb
    a0 alpha c rho tau ha0 halpha htau hlaw hc1 hc2 hmode hslack hdensity
  have hQ (x : Word ι) : T.queries x ≤ Q := by
    exact_mod_cast (hT x).1.trans hbudget
  refine ⟨T,fun x => ⟨hQ x,(hT x).2⟩,?_⟩
  intro p q hq hqn hqi hdisc
  exact bounded_loss_transfer p q a d hdeg hb T Q hQ (fun x => (hT x).2.2) eta tau hdisc
    (hRisk q hq hqn hqi)

set_option pp.fullNames true
#print axioms quadratic_density_error
#print axioms cut_density_six
#print axioms quadratic_cycle_error
#print axioms tree_loss_degree
#print axioms bounded_loss_transfer
#print axioms restoration_proxy_transfer

end Nightfall.AdaptiveSpectralRestoration
