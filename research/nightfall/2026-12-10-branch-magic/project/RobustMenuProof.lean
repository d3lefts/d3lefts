import RobustMenuStatements

namespace BranchMagic

theorem robust_menu_separation : robustMenuSeparation := by
  classical
  intro X Y I instX instC instY instI instN B g hB hg hf ε hε
  let i0 : I := Classical.choice instN
  let W := I → X × X
  let K : Set W := {w | ∀ i, ε ≤ dist (w i).1 (w i).2}
  let r : W → ℝ := fun w => ∑ i,
    (dist (B (w i).1) (B (w i0).1) +
      dist (B (w i).2) (B (w i0).1) +
      dist (g i (w i).1) (g i (w i).2))
  have hK : IsClosed K := by
    have he : K = ⋂ i : I, {w : W | ε ≤ dist (w i).1 (w i).2} := by
      ext w
      simp [K]
    rw [he]
    apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const (by fun_prop)
  have hr : Continuous r := by
    have hterm (i : I) : Continuous (fun w : W =>
      dist (B (w i).1) (B (w i0).1) +
      dist (B (w i).2) (B (w i0).1) +
      dist (g i (w i).1) (g i (w i).2)) := by
      have h1 : Continuous (fun w : W => B (w i).1) := hB.comp (by fun_prop)
      have h2 : Continuous (fun w : W => B (w i).2) := hB.comp (by fun_prop)
      have h0 : Continuous (fun w : W => B (w i0).1) := hB.comp (by fun_prop)
      have h3 : Continuous (fun w : W => g i (w i).1) := (hg i).comp (by fun_prop)
      have h4 : Continuous (fun w : W => g i (w i).2) := (hg i).comp (by fun_prop)
      exact ((h1.dist h0).add (h2.dist h0)).add (h3.dist h4)
    let f : I → W → ℝ := fun i w =>
      dist (B (w i).1) (B (w i0).1) + dist (B (w i).2) (B (w i0).1) +
      dist (g i (w i).1) (g i (w i).2)
    have hs (s : Finset I) : Continuous (fun w : W => ∑ i ∈ s, f i w) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : W => (0 : ℝ)))
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hterm i).add ih
    exact hs Finset.univ
  have hpos : ∀ w ∈ K, 0 < r w := by
    intro w hw
    have hnon : 0 ≤ r w := by
      dsimp only [r]
      exact Finset.sum_nonneg (fun i _ => by positivity)
    by_contra h
    have hz : r w=0 := le_antisymm (le_of_not_gt h) hnon
    have hzero (i : I) :
        dist (B (w i).1) (B (w i0).1)=0 ∧
        dist (B (w i).2) (B (w i0).1)=0 ∧
        dist (g i (w i).1) (g i (w i).2)=0 := by
      have hi : dist (B (w i).1) (B (w i0).1) +
          dist (B (w i).2) (B (w i0).1) +
          dist (g i (w i).1) (g i (w i).2) ≤ r w :=
        by
          dsimp only [r]
          apply Finset.single_le_sum (f := fun j : I =>
            dist (B (w j).1) (B (w i0).1) + dist (B (w j).2) (B (w i0).1) +
              dist (g j (w j).1) (g j (w j).2)) _ (Finset.mem_univ i)
          intro j _
          positivity
      rw [hz] at hi
      have ha := dist_nonneg (x := B (w i).1) (y := B (w i0).1)
      have hb := dist_nonneg (x := B (w i).2) (y := B (w i0).1)
      have hc := dist_nonneg (x := g i (w i).1) (y := g i (w i).2)
      exact ⟨by linarith,by linarith,by linarith⟩
    obtain ⟨i,hi⟩ := hf (B (w i0).1) ⟨(w i0).1,rfl⟩
    have hp := hzero i
    have he := hi (w i).1 (w i).2 (dist_eq_zero.mp hp.1)
      (dist_eq_zero.mp hp.2.1) (dist_eq_zero.mp hp.2.2)
    have hh : ε ≤ dist (w i).1 (w i).2 := hw i
    rw [he,dist_self] at hh
    linarith
  have hc : ∃ c : ℝ, 0<c ∧ ∀ w ∈ K, c≤r w := by
    by_cases hn : K.Nonempty
    · obtain ⟨w,hw,hmin⟩ := hK.isCompact.exists_isMinOn hn hr.continuousOn
      exact ⟨r w,hpos w hw,fun z hz => hmin hz⟩
    · exact ⟨1,by norm_num,fun w hw => (hn ⟨w,hw⟩).elim⟩
  obtain ⟨c,hc,hmin⟩ := hc
  let N : ℝ := Fintype.card I
  let δ := c/(6*N+1)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hd : 0 < δ := by
    dsimp [δ]
    exact div_pos hc (by linarith)
  refine ⟨δ,hd,?_⟩
  intro y
  by_contra hn
  push_neg at hn
  choose u v hu hv hgclose hfar using hn
  let w : W := fun i => (u i,v i)
  have hw : w ∈ K := hfar
  have hl := hmin w hw
  have hu' (i : I) : dist (B (u i)) (B (u i0)) ≤ 2*δ := by
    calc
      _ ≤ dist (B (u i)) y + dist y (B (u i0)) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm y]; linarith [hu i,hu i0]
  have hv' (i : I) : dist (B (v i)) (B (u i0)) ≤ 2*δ := by
    calc
      _ ≤ dist (B (v i)) y + dist y (B (u i0)) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm y]; linarith [hv i,hu i0]
  have hrle : r w ≤ 6*N*δ := by
    calc
      r w ≤ ∑ i : I, 6*δ := by
        apply Finset.sum_le_sum
        intro i _
        change dist (B (u i)) (B (u i0)) + dist (B (v i)) (B (u i0)) +
          dist (g i (u i)) (g i (v i)) ≤ 6*δ
        linarith [hu' i,hv' i,hgclose i]
      _ = 6*N*δ := by simp [N,nsmul_eq_mul]; ring
  have he : δ*(6*N+1)=c := by
    dsimp [δ]
    exact (div_mul_cancel₀ c (by linarith : 6*N+1≠0))
  nlinarith only [he,hrle,hl,hd]

theorem robust_menu_decoder : robustMenuDecoder := by
  classical
  intro X Y I instX instC instNX instY instI instNI B g hB hg hf ε hε
  obtain ⟨δ,hd,hs⟩ := robust_menu_separation X Y I B g hB hg hf ε hε
  let select : Y → I := fun y => Classical.choose (hs y)
  let Good (y : Y) (a : ℝ) (x : X) : Prop :=
    dist (B x) y ≤ δ ∧ dist (g (select y) x) a ≤ δ
  let decode : Y → ℝ → X := fun y a =>
    if h : ∃ x, Good y a x then Classical.choose h else Classical.choice instNX
  refine ⟨δ,hd,select,decode,?_⟩
  intro x y a hx ha
  have he : ∃ z, Good y a z := ⟨x,hx,ha⟩
  have hz : Good y a (Classical.choose he) := Classical.choose_spec he
  have hclose : dist (g (select y) x) (g (select y) (Classical.choose he)) ≤ 2*δ := by
    calc
      _ ≤ dist (g (select y) x) a +
          dist a (g (select y) (Classical.choose he)) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm a]; linarith [hz.2]
  have hres := Classical.choose_spec (hs y) x (Classical.choose he) hx hz.1 hclose
  simpa only [decode,dif_pos he] using hres

end BranchMagic
