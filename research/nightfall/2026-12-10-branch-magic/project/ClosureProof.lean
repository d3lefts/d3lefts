import ClosureStatements

namespace BranchMagic

theorem index_two_disk : indexTwoDisk := by
  intro I a b
  constructor
  · rintro ⟨x, y, hn, hd, hl⟩
    have hx : x ≠ 0 := by
      intro hx0
      have hy : y ≠ 0 := hn.resolve_left (fun h => h hx0)
      have hp : 0 < y^2 := sq_pos_of_ne_zero hy
      rw [hx0] at hd
      nlinarith
    refine ⟨-y / x, ?_⟩
    intro i
    have hi := hl i
    field_simp [hx]
    nlinarith only [hi]
  · rintro ⟨t, ht⟩
    let d : ℝ := 1 + t^2
    have hd : 0 < d := by dsimp [d]; positivity
    let x : ℝ := -1 / d
    let y : ℝ := -t*x
    have hx : x < 0 := by
      dsimp [x]
      exact div_neg_of_neg_of_pos (by norm_num) hd
    have hxd : x*d = -1 := by
      dsimp [x]
      field_simp [ne_of_gt hd]
    refine ⟨x, y, Or.inl (ne_of_lt hx), ?_, ?_⟩
    · calc
        x^2 + y^2 + 2*x = x*(x*d+2) := by dsimp [y, d]; ring
        _ = x := by rw [hxd]; ring
        _ ≤ 0 := hx.le
    · intro i
      rw [ht i]
      dsimp [y]
      ring

theorem index_two_moment : indexTwoMoment := by
  classical
  intro I inst a b t hl hr hi
  simp_rw [hl] at hr hi
  have hs : (∑ i, (a i)^2) = 0 := by
    by_cases ht : t = 0
    · simpa [ht] using hr
    · have hprod : t * (∑ i, (a i)^2) = 0 := by
        calc
          _ = ∑ i, a i * (t * a i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = 0 := hi
      exact (mul_eq_zero.mp hprod).resolve_left ht
  intro i
  have hle : (a i)^2 ≤ ∑ j, (a j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
  rw [hs] at hle
  have ha : a i = 0 := by
    by_contra hne
    have hp : 0 < (a i)^2 := sq_pos_of_ne_zero hne
    linarith
  exact ⟨ha, by rw [hl i, ha, mul_zero]⟩

theorem binary_recovery_bound : binaryRecoveryBound := by
  intro X inst instD q T decode
  let A := Finset.univ.filter (fun x => decode (T x) = x)
  have hinj : Function.Injective (fun x : A => T x.val) := by
    intro x y h
    apply Subtype.ext
    have hx : decode (T x.val) = x.val := (Finset.mem_filter.mp x.property).2
    have hy : decode (T y.val) = y.val := (Finset.mem_filter.mp y.property).2
    exact hx.symm.trans ((congrArg decode h).trans hy)
  apply le_min
  · have hc := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at hc
    simpa only [Fintype.card_fin] using hc
  · exact Finset.card_le_univ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steane_complement_access : steaneComplementAccess := by
  unfold steaneComplementAccess
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steane_off_diagonal : steaneOffDiagonal := by
  unfold steaneOffDiagonal
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_unique_alternating : seedUniqueAlternating := by
  unfold seedUniqueAlternating
  decide

end BranchMagic
