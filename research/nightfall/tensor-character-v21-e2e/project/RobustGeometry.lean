import RobustGeometryModels
namespace Nightfall.TensorCharacterV12.RobustGeometry
open Finset
set_option maxHeartbeats 10000000
theorem hd_triangle {I : Type*} [Fintype I] [DecidableEq I]
    (x y z : I → Bool) : hd x z ≤ hd x y + hd y z := by
  unfold hd
  calc
    _ ≤ ((univ.filter fun i => x i ≠ y i) ∪ (univ.filter fun i => y i ≠ z i)).card := by
      apply Finset.card_le_card
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      apply Finset.mem_union.mpr
      by_cases hxy : x i = y i
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hyz => h (hxy.trans hyz)⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
    _ ≤ _ := Finset.card_union_le _ _

theorem hd_symm {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → Bool) : hd x y = hd y x := by
  unfold hd
  congr 1
  ext i
  simp [ne_comm]

theorem local_encoder_distance {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (E : (K → A) → (I → Bool)) (L : I → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i, z j = z' j) → E z i = E z' i)
    (j : K) (z z' : K → A) (hz : ∀ k, k ≠ j → z k = z' k) :
    hd (E z) (E z') ≤ (incidence L j).card := by
  apply Finset.card_le_card
  intro i hi
  have hne := (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hj
  apply hne
  apply hlocal i z z'
  intro k hk
  exact hz k (fun he => hj (he ▸ hk))

theorem robust_light_pair {I K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    (C : Set (I → Bool)) (D t : ℕ)
    (E : (K → A) → (I → Bool)) (R : (I → Bool) → (K → A)) (L : I → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i, z j = z' j) → E z i = E z' i)
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (j : K) (hj : 2*t+(incidence L j).card < D)
    (z z' : K → A) (x x' : I → Bool)
    (hx : x ∈ C) (hx' : x' ∈ C)
    (hr : R x = z) (hr' : R x' = z')
    (he : hd (E z) x ≤ t) (he' : hd (E z') x' ≤ t)
    (hz : ∀ k, k ≠ j → z k = z' k) : z = z' := by
  have h1 := local_encoder_distance E L hlocal j z z' hz
  have h2 := hd_triangle x (E z) x'
  have h3 := hd_triangle (E z) (E z') x'
  rw [hd_symm x (E z)] at h2
  have hxx : x = x' := by
    by_contra hne
    have h := hD x hx x' hx' hne
    omega
  rw [← hr, ← hr', hxx]

theorem heavy_incidence_bound {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (L : I → Finset K) (b s : ℕ) (hL : ∀ i, (L i).card ≤ b) :
    s * (univ.filter fun j => s ≤ (incidence L j).card).card ≤ b * Fintype.card I := by
  let H : Finset K := univ.filter fun j => s ≤ (incidence L j).card
  change s * H.card ≤ b * Fintype.card I
  calc
    _ = ∑ _j ∈ H, s := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ H, (incidence L j).card := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j : K, (incidence L j).card := Finset.sum_le_sum_of_subset (Finset.subset_univ H)
    _ = ∑ j : K, ∑ i : I, if j ∈ L i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp [incidence, Finset.sum_filter]
    _ = ∑ i : I, ∑ j : K, if j ∈ L i then 1 else 0 := Finset.sum_comm
    _ = ∑ i : I, (L i).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ _i : I, b := Finset.sum_le_sum fun i _ => hL i
    _ = _ := by simp [Nat.mul_comm]

theorem rectangle_mem {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (x : K → A) : x ∈ rectangle R ↔ ∀ i, x i ∈ R i := by
  classical
  simp [rectangle]

theorem rectangle_double_bound {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (U : Finset (K → A)) (hU : U ⊆ rectangle R)
    (hiso : Isolated U) (i : K) (a b : A) (ha : a ∈ R i) (hb : b ∈ R i)
    (hab : a ≠ b) : 2*U.card ≤ (rectangle R).card := by
  classical
  let swap (x : K → A) := Function.update x i (if x i = a then b else a)
  let g (x : K → A) (flag : Bool) := if flag then swap x else x
  have hswap (x : K → A) : swap x i ≠ x i := by
    by_cases h : x i = a
    · simp [swap,h,Ne.symm hab]
    · simp [swap,h,Ne.symm h]
  have hout (x : K → A) (flag : Bool) (j : K) (hj : j ≠ i) : g x flag j = x j := by
    cases flag <;> simp [g,swap,Function.update_of_ne hj]
  have hmem (x : K → A) (hx : x ∈ U) (flag : Bool) : g x flag ∈ rectangle R := by
    apply (rectangle_mem R _).mpr
    intro j
    by_cases hj : j = i
    · subst j
      cases flag
      · exact (rectangle_mem R x).mp (hU hx) i
      · change swap x i ∈ R i
        by_cases h : x i = a <;> simp [swap,h,ha,hb]
    · rw [hout x flag j hj]
      exact (rectangle_mem R x).mp (hU hx) j
  let F : {x // x ∈ U} × Bool → {x // x ∈ rectangle R} :=
    fun p => ⟨g p.1.val p.2,hmem p.1.val p.1.property p.2⟩
  have hF : Function.Injective F := by
    rintro ⟨p,bp⟩ ⟨q,bq⟩ h
    have he : g p.val bp = g q.val bq := congrArg Subtype.val h
    have hpq : p = q := by
      apply Subtype.ext
      apply hiso p.val p.property q.val q.property i
      intro j hj
      calc
        p.val j = g p.val bp j := (hout _ _ _ hj).symm
        _ = g q.val bq j := congrFun he j
        _ = q.val j := hout _ _ _ hj
    subst q
    have hflag : bp = bq := by
      cases bp <;> cases bq
      · rfl
      · exact False.elim (hswap p.val (congrFun he i).symm)
      · exact False.elim (hswap p.val (congrFun he i))
      · rfl
    subst bq
    rfl
  have hcard := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Nat.mul_comm] using hcard

theorem rectangle_mode_bound {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (U : Finset (K → A)) (m : K → A)
    (hm : ∀ i, m i ∈ R i) (hU : U ⊆ rectangle R) (hiso : Isolated U) :
    (U.erase m).card ≤ (rectangle R \ U).card := by
  classical
  by_cases h : ∃ i : K, ∃ a b : A, a ∈ R i ∧ b ∈ R i ∧ a ≠ b
  · obtain ⟨i,a,b,ha,hb,hab⟩ := h
    have hcard := rectangle_double_bound R U hU hiso i a b ha hb hab
    have he := Finset.card_le_card (Finset.erase_subset m U)
    rw [Finset.card_sdiff_of_subset hU]
    omega
  · have he : U.erase m = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hn : z ≠ m := (Finset.mem_erase.mp hz).1
      apply hn
      funext i
      by_contra hne
      exact h ⟨i,z i,m i,(rectangle_mem R z).mp (hU (Finset.mem_erase.mp hz).2) i,hm i,hne⟩
    simp [he]
end Nightfall.TensorCharacterV12.RobustGeometry
#print axioms Nightfall.TensorCharacterV12.RobustGeometry.hd_triangle
#print axioms Nightfall.TensorCharacterV12.RobustGeometry.hd_symm
#print axioms Nightfall.TensorCharacterV12.RobustGeometry.local_encoder_distance
#print axioms Nightfall.TensorCharacterV12.RobustGeometry.robust_light_pair
#print axioms Nightfall.TensorCharacterV12.RobustGeometry.heavy_incidence_bound
#print axioms Nightfall.TensorCharacterV12.RobustGeometry.rectangle_mem
#print axioms Nightfall.TensorCharacterV12.RobustGeometry.rectangle_double_bound
#print axioms Nightfall.TensorCharacterV12.RobustGeometry.rectangle_mode_bound
