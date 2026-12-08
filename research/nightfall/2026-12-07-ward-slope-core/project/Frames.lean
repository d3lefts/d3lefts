import Transport

/-! Squared-entry frame realization of AST v2 Theorem 2.1.
No flag/Gram correspondence is assumed in the matrix identities:
the actual complex Gram sums are written as diagonal plus off-diagonal energies.
The order constraint is on the nonzero entries in an adapted basis. -/
open scoped BigOperators
namespace Nightfall.WardSlopeCore

theorem uniform_mass {I : Type*} [Fintype I] (n : ℝ)
    (hn : 0 < n) (hcard : (∑ _ : I, (1:ℝ)) = n) :
    (∑ _ : I, (1/n:ℝ)) = 1 := by
  calc
    _ = (1/n)*(∑ _ : I, (1:ℝ)) := by rw [Finset.mul_sum]; simp
    _ = 1 := by rw [hcard]; field_simp [ne_of_gt hn]

theorem normalized_chi_raw {I : Type*} [Fintype I] (c : I → ℝ)
    (n m : ℝ) (hn : 0 < n) (hm : 0 < m)
    (hcard : (∑ _ : I, (1:ℝ)) = n) (hs : (∑ i, c i) = n*m) :
    (∑ i, (1/n)*(c i/m-1)^2) = ((∑ i, (c i)^2)/n)/m^2-1 := by
  calc
    _ = ∑ i, ((1/(n*m^2))*(c i)^2-(2/(n*m))*c i+(1/n)*(1:ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [ne_of_gt hn, ne_of_gt hm] <;> ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hcard, hs]
      field_simp [ne_of_gt hn, ne_of_gt hm] <;> ring

theorem source_chi_from_energy {I : Type*} [Fintype I] (c : I → ℝ)
    (n m e : ℝ) (hn : 0 < n) (hm : 0 < m) (he : e < 1)
    (hcard : (∑ _ : I, (1:ℝ)) = n) (hs : (∑ i, c i) = n*m)
    (hbudget : (∑ i, (c i-1)^2) ≤ e*n) :
    (∑ i, (1/n)*(c i/m-1)^2) ≤ e/(1-e) := by
  have hid : (∑ i, (c i-1)^2) = (∑ i, (c i)^2)-2*n*m+n := by
    calc
      _ = ∑ i, ((c i)^2-2*c i+1) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hcard, hs]
        ring
  have havg : (∑ i, (c i)^2)/n ≤ e+2*m-1 := by
    apply (div_le_iff₀ hn).2
    nlinarith only [hid,hbudget]
  calc
    _ = ((∑ i, (c i)^2)/n)/m^2-1 := normalized_chi_raw c n m hn hm hcard hs
    _ ≤ (e+2*m-1)/m^2-1 :=
      sub_le_sub_right (div_le_div_of_nonneg_right havg (sq_nonneg m)) _
    _ = (e-(m-1)^2)/m^2 := by field_simp [ne_of_gt hm]; ring
    _ ≤ e/(1-e) := source_chi_bound e m he hm

theorem target_chi_from_energy {I : Type*} [Fintype I] (c : I → ℝ)
    (n m η : ℝ) (hn : 0 < n) (hm : 0 < m)
    (hcard : (∑ _ : I, (1:ℝ)) = n) (hs : (∑ i, c i) = n*m)
    (hbudget : n*(∑ i, (c i)^2) ≤ (1+η)*(n*m)^2) :
    (∑ i, (1/n)*(c i/m-1)^2) ≤ η := by
  have hdiag : (∑ i, (c i)^2) ≤ n*((1+η)*m^2) := by
    apply (mul_le_mul_left₀ hn).1
    calc
      _ ≤ (1+η)*(n*m)^2 := hbudget
      _ = _ := by ring
  have havg : (∑ i, (c i)^2)/n ≤ (1+η)*m^2 := by
    apply (div_le_iff₀ hn).2
    nlinarith only [hdiag]
  have hquot : ((∑ i, (c i)^2)/n)/m^2 ≤ 1+η := by
    apply (div_le_iff₀ (by positivity : 0 < m^2)).2
    exact havg
  rw [normalized_chi_raw c n m hn hm hcard hs]
  linarith

-- General full-rank energy array. The positive card parameters are the real
-- casts of source and target dimensions, expressed via sums of ones.
theorem squared_entry_frame_envelope {S T : Type*} [Fintype S] [Fintype T]
    (w : S → T → ℝ) (X : S → ℝ) (Y : T → ℝ)
    (R D e η : ℝ) (hR : 0 < R) (hD : 0 < D)
    (hRc : (∑ _ : S, (1:ℝ)) = R) (hDc : (∑ _ : T, (1:ℝ)) = D)
    (he0 : 0 ≤ e) (he1 : e < 1) (hη : 0 ≤ η)
    (hw : ∀ a b, 0 ≤ w a b)
    (hX0 : ∀ a, 0 ≤ X a) (hX1 : ∀ a, X a ≤ 1)
    (hY0 : ∀ b, 0 ≤ Y b) (hY1 : ∀ b, Y b ≤ 1)
    (hs : (∑ a, ((∑ b, w a b)-1)^2) ≤ e*R)
    (ht : D*(∑ b, (∑ a, w a b)^2) ≤ (1+η)*(∑ a, ∑ b, w a b)^2)
    (hflag : ∀ a b, w a b ≠ 0 → Y b ≤ X a) :
    (∑ b, (1/D)*Y b) ≤
      targetEnvelope η (sourceEnvelope (e/(1-e)) (∑ a, (1/R)*X a)) := by
  let c : S → ℝ := fun a => ∑ b, w a b
  let d : T → ℝ := fun b => ∑ a, w a b
  let E : ℝ := ∑ a, c a
  have hcn : ∀ a, 0 ≤ c a := fun a => Finset.sum_nonneg (fun b _ => hw a b)
  have hdn : ∀ b, 0 ≤ d b := fun b => Finset.sum_nonneg (fun a _ => hw a b)
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun a _ => hcn a)
  have hEs : 0 < E := by
    by_contra! h
    have hzero : E = 0 := le_antisymm h hE0
    have hcz : ∀ a, c a = 0 := by
      intro a
      have ha : c a ≤ E := Finset.single_le_sum (fun b _ => hcn b) (Finset.mem_univ a)
      linarith [hcn a]
    have hsource : (∑ a, (c a-1)^2) ≤ e*R := hs
    simp only [hcz, zero_sub, neg_sq, one_pow, hRc] at hsource
    nlinarith [mul_pos (sub_pos.mpr he1) hR]
  have hEd : (∑ b, d b) = E := by
    dsimp [d,E,c]
    exact Finset.sum_comm
  let m := E/R
  let m' := E/D
  have hm : 0 < m := div_pos hEs hR
  have hm' : 0 < m' := div_pos hEs hD
  have hcm : (∑ a, c a) = R*m := by
    change E = R*(E/R)
    field_simp [ne_of_gt hR]
  have hdm : (∑ b, d b) = D*m' := by
    rw [hEd]
    change E = D*(E/D)
    field_simp [ne_of_gt hD]
  let u : S → ℝ := fun _ => 1/R
  let v : T → ℝ := fun _ => 1/D
  let rho : S → ℝ := fun a => c a/m
  let tau : T → ℝ := fun b => d b/m'
  let π : S → T → ℝ := fun a b => w a b/E
  have hS : ∀ a, ∑ b, π a b = u a*rho a := by
    intro a
    dsimp [π,u,rho,m]
    rw [← Finset.sum_div]
    change c a/E = (1/R)*(c a/(E/R))
    field_simp [ne_of_gt hR, ne_of_gt hEs] <;> ring
  have hT : ∀ b, ∑ a, π a b = v b*tau b := by
    intro b
    dsimp [π,v,tau,m']
    rw [← Finset.sum_div]
    change d b/E = (1/D)*(d b/(E/D))
    field_simp [ne_of_gt hD, ne_of_gt hEs] <;> ring
  have hmass : (∑ a, ∑ b, π a b) = 1 := by
    dsimp [π]
    simp_rw [← Finset.sum_div]
    change E/E = 1
    exact div_self (ne_of_gt hEs)
  have hρ1 : (∑ a, u a*rho a) = 1 := by
    simp_rw [← hS]
    exact hmass
  have hτ1 : (∑ b, v b*tau b) = 1 := by
    simp_rw [← hT]
    rw [Finset.sum_comm]
    exact hmass
  have hχs : (∑ a, u a*(rho a-1)^2) ≤ e/(1-e) :=
    source_chi_from_energy c R m e hR hm he1 hRc hcm hs
  have hbudget : D*(∑ b, (d b)^2) ≤ (1+η)*(D*m')^2 := by
    have hEq : E = D*m' := hEd.symm.trans hdm
    have ht' : D*(∑ b, (d b)^2) ≤ (1+η)*E^2 := ht
    simpa only [← hEq] using ht'
  have hχt : (∑ b, v b*(tau b-1)^2) ≤ η :=
    target_chi_from_energy d D m' η hD hm' hDc hdm hbudget
  have hπflag : ∀ a b, π a b ≠ 0 → Y b ≤ X a := by
    intro a b hz
    apply hflag a b
    intro hwz
    apply hz
    simp [π,hwz]
  exact two_sided_finite_envelope u rho X v tau Y π
    (∑ a, u a*X a) (∑ b, v b*Y b) (e/(1-e)) η
    (fun _ => by dsimp [u]; positivity)
    (fun _ => by dsimp [v]; positivity)
    (fun a => div_nonneg (hcn a) (le_of_lt hm))
    (fun b => div_nonneg (hdn b) (le_of_lt hm'))
    hX0 hX1 hY0 hY1
    (uniform_mass R hR hRc) (uniform_mass D hD hDc) hρ1 hτ1 rfl rfl
    (div_nonneg he0 (le_of_lt (sub_pos.mpr he1))) hη hχs hχt
    (fun a b => div_nonneg (hw a b) hE0) hS hT hπflag

-- AST (1), written in an adapted coordinate basis. The first sum is the
-- diagonal of the block Gram error and the second its squared off-diagonals.
noncomputable def blockGramError {S T J : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq J] (B : S → T → ℂ) (block : S → J) : ℝ :=
  (∑ a, ((∑ b, ‖B a b‖^2)-1)^2) +
    ∑ a, ∑ a', if a ≠ a' ∧ block a = block a' then
      ‖∑ b, star (B a b) * B a' b‖^2 else 0

noncomputable def targetGramTraceSq {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq T] (B : S → T → ℂ) : ℝ :=
  (∑ b, (∑ a, ‖B a b‖^2)^2) +
    ∑ b, ∑ b', if b ≠ b' then ‖∑ a, B a b * star (B a b')‖^2 else 0

-- Actual complex frames: the entry-weight theorem requires no additional
-- divergence assumption. Choosing threshold indicators gives the full rank
-- profile of AST 2.1 in adapted coordinates, including discarded directions.
theorem complex_frame_envelope {S T J : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] [DecidableEq J]
    (B : S → T → ℂ) (block : S → J) (X : S → ℝ) (Y : T → ℝ)
    (R D e η : ℝ) (hR : 0 < R) (hD : 0 < D)
    (hRc : (∑ _ : S, (1:ℝ)) = R) (hDc : (∑ _ : T, (1:ℝ)) = D)
    (he0 : 0 ≤ e) (he1 : e < 1) (hη : 0 ≤ η)
    (hX0 : ∀ a, 0 ≤ X a) (hX1 : ∀ a, X a ≤ 1)
    (hY0 : ∀ b, 0 ≤ Y b) (hY1 : ∀ b, Y b ≤ 1)
    (hs : blockGramError B block ≤ e*R)
    (ht : D*targetGramTraceSq B ≤ (1+η)*(∑ a, ∑ b, ‖B a b‖^2)^2)
    (hflag : ∀ a b, B a b ≠ 0 → Y b ≤ X a) :
    (∑ b, (1/D)*Y b) ≤
      targetEnvelope η (sourceEnvelope (e/(1-e)) (∑ a, (1/R)*X a)) := by
  apply squared_entry_frame_envelope (fun a b => ‖B a b‖^2) X Y R D e η
    hR hD hRc hDc he0 he1 hη (fun a b => sq_nonneg _) hX0 hX1 hY0 hY1
  · unfold blockGramError at hs
    have hn : 0 ≤ ∑ a, ∑ a', if a ≠ a' ∧ block a = block a' then
        ‖∑ b, star (B a b)*B a' b‖^2 else 0 := by
      apply Finset.sum_nonneg
      intro a _
      apply Finset.sum_nonneg
      intro a' _
      split_ifs <;> positivity
    linarith
  · unfold targetGramTraceSq at ht
    have hn : 0 ≤ ∑ b, ∑ b', if b ≠ b' then
        ‖∑ a, B a b*star (B a b')‖^2 else 0 := by
      apply Finset.sum_nonneg
      intro b _
      apply Finset.sum_nonneg
      intro b' _
      split_ifs <;> positivity
    nlinarith [mul_nonneg (le_of_lt hD) hn]
  · intro a b hz
    apply hflag a b
    intro hb
    apply hz
    simp [hb]

end Nightfall.WardSlopeCore
