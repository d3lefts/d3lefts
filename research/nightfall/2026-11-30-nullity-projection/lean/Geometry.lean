import GeometryModels

namespace Nightfall.TensorCharacterV12.Wave4
open Finset
set_option maxHeartbeats 10000000
theorem tensor_independent {B P K : Type*} [Fintype B]
    (p : B → P → F2) (b : B → K → F2)
    (hp : LinearIndependent F2 p) (hb : ∀ i, b i ≠ 0) :
    LinearIndependent F2 (tens p b) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hy : ∃ y, b i y ≠ 0 := by
    by_contra! h
    exact hb i (funext h)
  obtain ⟨y,hy⟩ := hy
  have hz : ∑ j, (c j*b j y) • p j = 0 := by
    funext x
    have h := congrFun hc (x,y)
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tens,mul_assoc,mul_left_comm,mul_comm] using h
  exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hp) _ hz i)).resolve_right hy

theorem tensor_rank_mono {I P K : Type*} [Fintype I] [Fintype P] [Fintype K]
    (p : I → P → F2) (b : I → K → F2) (hb : ∀ i, b i ≠ 0) :
    rowRank p ≤ rowRank (tens p b) := by
  classical
  obtain ⟨B,a,ha,hsp,hli⟩ := exists_linearIndependent' F2 p
  letI : Finite B := Finite.of_injective a ha
  letI : Fintype B := Fintype.ofFinite B
  have hli' : LinearIndependent F2 (tens p b ∘ a) :=
    tensor_independent (p ∘ a) (b ∘ a) hli (fun j => hb (a j))
  have hsub : Submodule.span F2 (Set.range (tens p b ∘ a)) ≤
      Submodule.span F2 (Set.range (tens p b)) := by
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨a j,rfl⟩
  unfold rowRank
  rw [← hsp,finrank_span_eq_card hli,← finrank_span_eq_card hli']
  exact Submodule.finrank_mono hsub

theorem rank_equal_splits {I P K : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] [Fintype K]
    (p : I → P → F2) (b : I → K → F2) (hb : ∀ i, b i ≠ 0)
    (heq : rowRank (tens p b) = rowRank p) (v : K → F2) :
    Splits p (univ.filter (fun i => b i = v)) := by
  classical
  obtain ⟨B,a,ha,hsp,hli⟩ := exists_linearIndependent' F2 p
  letI : Finite B := Finite.of_injective a ha
  letI : Fintype B := Fintype.ofFinite B
  have hli' : LinearIndependent F2 (tens p b ∘ a) :=
    tensor_independent (p ∘ a) (b ∘ a) hli (fun j => hb (a j))
  have hsub : Submodule.span F2 (Set.range (tens p b ∘ a)) ≤
      Submodule.span F2 (Set.range (tens p b)) := by
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨a j,rfl⟩
  have hsp' : Submodule.span F2 (Set.range (tens p b ∘ a)) =
      Submodule.span F2 (Set.range (tens p b)) := by
    apply Submodule.eq_of_le_of_finrank_eq hsub
    rw [finrank_span_eq_card hli']
    change Fintype.card B = rowRank (tens p b)
    rw [heq]
    unfold rowRank
    rw [← hsp,finrank_span_eq_card hli]
  have hold (i : I) : ∃ c : B → F2, ∀ x, p i x = ∑ j, c j*p (a j) x := by
    have hm : p i ∈ Submodule.span F2 (Set.range (p ∘ a)) := by
      rw [hsp]
      exact Submodule.subset_span ⟨i,rfl⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F2)).mp hm
    refine ⟨c,fun x => ?_⟩
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply] using (congrFun hc x).symm
  have hnew (i : I) : ∃ d : B → F2, ∀ x y, p i x*b i y =
      ∑ j, d j*(p (a j) x*b (a j) y) := by
    have hm : tens p b i ∈ Submodule.span F2 (Set.range (tens p b ∘ a)) := by
      rw [hsp']
      exact Submodule.subset_span ⟨i,rfl⟩
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F2)).mp hm
    refine ⟨d,fun x y => ?_⟩
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,tens] using (congrFun hd (x,y)).symm
  choose c hc using hold
  choose d hd using hnew
  have hcoeff (i : I) (j : B) (y : K) : c i j*b i y = d i j*b (a j) y := by
    apply hli.eq_coords_of_eq (f := fun k => c i k*b i y) (g := fun k => d i k*b (a k) y) ?_ j
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    calc
      _ = (∑ k, c i k*p (a k) x)*b i y := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = p i x*b i y := by rw [← hc i x]
      _ = ∑ k, d i k*(p (a k) x*b (a k) y) := hd i x y
      _ = _ := by apply Finset.sum_congr rfl; intro k _; ring
  have htwo (z : F2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmatch (i : I) (j : B) (h : c i j ≠ 0) : b i = b (a j) := by
    have h1 := (htwo (c i j)).resolve_left h
    rcases htwo (d i j) with h0 | h1'
    · exfalso
      apply hb i
      funext y
      simpa [h1,h0] using hcoeff i j y
    · funext y
      simpa [h1,h1'] using hcoeff i j y
  intro alpha hz x
  let A := (univ : Finset I).filter (fun i => b i = v)
  have hs (S : Finset I) (y : P) :
      (∑ i ∈ S, alpha i*p i y) =
        ∑ j : B, (∑ i ∈ S, alpha i*c i j)*p (a j) y := by
    calc
      _ = ∑ i ∈ S, ∑ j : B, (alpha i*c i j)*p (a j) y := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hc i y,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
  have hzero : ∀ j : B, ∑ i : I, alpha i*c i j = 0 := by
    apply (Fintype.linearIndependent_iff.mp hli)
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply]
    rw [← hs univ y]
    exact hz y
  have hgroup (j : B) : ∑ i ∈ A, alpha i*c i j = 0 := by
    by_cases hj : b (a j) = v
    · rw [← hzero j]
      apply Finset.sum_subset (Finset.subset_univ A)
      intro i _ hi
      have hcv : c i j = 0 := by
        by_contra hn
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hmatch i j hn).trans hj⟩)
      simp [hcv]
    · apply Finset.sum_eq_zero
      intro i hi
      have hcv : c i j = 0 := by
        by_contra hn
        exact hj ((hmatch i j hn).symm.trans (Finset.mem_filter.mp hi).2)
      simp [hcv]
  change (∑ i ∈ A, alpha i*p i x) = 0
  rw [hs A x]
  simp [hgroup]

theorem splits_extend {I P K : Type*} [Fintype I]
    (p : I → P → F2) (b : I → K → F2) (A : Finset I)
    (hs : Splits p A) : Splits (tens p b) A := by
  intro c hc z
  have hz : ∀ x, ∑ i, (c i*b i z.2)*p i x = 0 := by
    intro x
    simpa [tens,mul_assoc,mul_left_comm,mul_comm] using hc (x,z.2)
  simpa [tens,mul_assoc,mul_left_comm,mul_comm] using hs (fun i => c i*b i z.2) hz z.1

theorem prefix_splits_of_le {I K : Type*} [Fintype I]
    (f : I → ℕ → K → F2) (A : Finset I) (j L : ℕ)
    (hj : j ≤ L) (hs : Splits (prefixTensor f j) A) :
    Splits (prefixTensor f L) A := by
  induction L with
  | zero =>
    have he : j = 0 := by omega
    subst j
    exact hs
  | succ L ih =>
    by_cases he : j = L+1
    · subst j
      exact hs
    · exact splits_extend (prefixTensor f L) (fun i => f i L) A (ih (by omega))

theorem prefix_initial_rank {I K : Type*} [Nonempty I]
    (f : I → ℕ → K → F2) : rowRank (prefixTensor f 0) = 1 := by
  classical
  let e : Coord K 0 → F2 := fun _ => 1
  have hr : Set.range (prefixTensor f 0) = {e} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact Set.mem_singleton e
    · intro hx
      have hxe : x = e := hx
      exact ⟨Classical.choice (inferInstance : Nonempty I),hxe.symm⟩
  have hne : e ≠ 0 := by
    intro he
    have hz := congrFun he PUnit.unit
    exact one_ne_zero hz
  unfold rowRank
  rw [hr]
  exact finrank_span_singleton hne

theorem connected_locality {I K : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0)
    (hcon : Connected (prefixTensor f L)) :
    ((range L).filter (Varying f)).card + 1 ≤ rowRank (prefixTensor f L) := by
  classical
  have hmono (j : ℕ) : rowRank (prefixTensor f j) ≤ rowRank (prefixTensor f (j+1)) :=
    tensor_rank_mono (prefixTensor f j) (fun i => f i j) (fun i => hb i j)
  have hstrict (j : ℕ) (hj : j < L) (hv : Varying f j) :
      rowRank (prefixTensor f j) < rowRank (prefixTensor f (j+1)) := by
    by_contra! h
    have heq : rowRank (prefixTensor f (j+1)) = rowRank (prefixTensor f j) := le_antisymm h (hmono j)
    obtain ⟨i,i',hii⟩ := hv
    let A := (univ : Finset I).filter (fun k => f k j = f i j)
    have hne : A.Nonempty := ⟨i,by simp [A]⟩
    have hproper : A ≠ univ := by
      intro he
      have hm : i' ∈ A := he.symm ▸ Finset.mem_univ i'
      exact hii ((Finset.mem_filter.mp hm).2.symm)
    have hsplit : Splits (prefixTensor f j) A :=
      rank_equal_splits (prefixTensor f j) (fun i => f i j) (fun i => hb i j) heq (f i j)
    exact hcon A hne hproper (prefix_splits_of_le f A j L (by omega) hsplit)
  have hmain : ∀ j ≤ L, ((range j).filter (Varying f)).card + 1 ≤ rowRank (prefixTensor f j) := by
    intro j
    induction j with
    | zero => intro _; simp [prefix_initial_rank f]
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      have hR : range (j+1) = insert j (range j) := by
        ext k
        simp only [Finset.mem_range,Finset.mem_insert]
        omega
      rw [hR,Finset.filter_insert]
      split
      · rename_i hv
        rw [Finset.card_insert_of_notMem (by simp)]
        have hs := hstrict j (by omega) hv
        omega
      · have hm := hmono j
        omega
  exact hmain L le_rfl

end Nightfall.TensorCharacterV12.Wave4
