import GSPManuscriptStatementsA

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6
open Nightfall.GSP.Information

theorem random_initialization_35 : RandomInitialization35 := by
  classical
  intro m
  dsimp only
  let p0 : Fin (m+3) := ⟨0, by omega⟩
  let p1 : Fin (m+3) := ⟨m+2, by omega⟩
  let prob := RandomInitialization.parameters m
  have hp0 : prob p0 = 0 := by simp [prob,p0,RandomInitialization.parameters]
  have hp1 : prob p1 = 1 := by
    have hn : (m:ℝ)+2 ≠ 0 := by positivity
    simp [prob,p1,RandomInitialization.parameters,Nat.cast_add,hn]
  have hp : ∀ i, 0 ≤ prob i ∧ prob i ≤ 1 := by
    intro i
    have hpos : (0:ℝ) < (m:ℝ)+2 := by positivity
    have hi : i.val ≤ m+2 := by omega
    have hc : (i.val:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast hi
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,(div_le_one hpos).2 hc⟩
  have ho := RandomInitialization.original_normalized p0 prob hp
  have hw := RandomInitialization.init_normalized prob hp
  refine ⟨?_,RandomInitialization.all_original_laws_distinct p0 prob
    (RandomInitialization.parameters_injective m),ho.1,ho.2,?_,?_,hw.1,hw.2,?_,?_⟩
  · simp [RandomInitialization.Original] <;> omega
  · intro x y
    unfold RandomInitialization.reducedKernel
    split_ifs <;> norm_num
  · intro x
    simp [RandomInitialization.reducedKernel]
  · intro x w final
    exact RandomInitialization.original_word_formula p0 prob hp0 w final x
  · intro Z _ _ o L w hw0 hw1 he
    exact RandomInitialization.three_state_necessary p0 p1 prob hp0 hp1 o L w hw0 hw1 he

/-- Explicit enumeration of the actual cancellation graph's nodes. -/
def nodeEquiv (J : Type) : Noisy.Node J ≃ Sum Unit (Sum Unit (Sum Unit J)) where
  toFun
    | .c => .inl ()
    | .a => .inr (.inl ())
    | .b => .inr (.inr (.inl ()))
    | .x j => .inr (.inr (.inr j))
  invFun
    | .inl _ => .c
    | .inr (.inl _) => .a
    | .inr (.inr (.inl _)) => .b
    | .inr (.inr (.inr j)) => .x j
  left_inv i := by cases i <;> rfl
  right_inv i := by
    rcases i with u | u
    · cases u; rfl
    · rcases u with u | u
      · cases u; rfl
      · rcases u with u | j
        · cases u; rfl
        · rfl

theorem node_card (k : ℕ) : Fintype.card (Noisy.Node (Fin k)) = k+3 := by
  rw [Fintype.card_congr (nodeEquiv (Fin k))]
  simp <;> omega

theorem register_card (n : ℕ) : Fintype.card (Fin n → Noisy.F) = 2^n := by
  simp [Noisy.F,Fintype.card_fun,ZMod.card]

theorem noisy_closure_63 : NoisyClosure63 := by
  classical
  intro k n Z _ _ e d η ε Q hrecord hη hη' hε hnonneg hQ
  have hc : Function.Injective (e .c) := Function.LeftInverse.injective hrecord
  have h := Noisy.robust_cancellation_injective e η ε Q hη hη' hε hQ hc
  have hcard (i : Noisy.Node (Fin k)) : 2^n ≤ Fintype.card (Z i) := by
    rw [←register_card n]
    exact Fintype.card_le_of_injective (e i) (h i)
  refine ⟨h,hcard,?_⟩
  rw [Fintype.card_pi,←node_card k,mul_comm (Fintype.card (Noisy.Node (Fin k))) n,pow_mul]
  calc
    (2^n) ^ Fintype.card (Noisy.Node (Fin k)) =
      ∏ _i : Noisy.Node (Fin k), 2^n := by simp
    _ ≤ ∏ i : Noisy.Node (Fin k), Fintype.card (Z i) :=
      Finset.prod_le_prod' (fun i _ => hcard i)

theorem noisy_closure_attainment_63 : NoisyClosureAttainment63 := by
  classical
  intro k n η ε hη hη' hε
  let e := fun (_i : Noisy.Node (Fin k)) (x : Fin n → Noisy.F) => x
  let flatten := fun (z : Plant (fun _ : Noisy.Node (Fin k) => Fin n → Noisy.F))
    (t : Noisy.Node (Fin k) × Fin n) => z t.1 t.2
  let Q := fun z => sliceMass (Noisy.encode e) (Noisy.noisyLaw η (flatten z))
  have he (s : Noisy.Flat (Fin k) n) : flatten (Noisy.encode e s) = s := by
    funext t
    cases t
    rfl
  refine ⟨Q,?_,⟨?_,?_⟩,?_⟩
  · intro z z'
    exact slice_nonneg _ _ (Noisy.noisyLaw_nonneg η hη (by linarith) _) _
  · intro z
    change ∑ z',sliceMass (Noisy.encode e) (Noisy.noisyLaw η (flatten z)) z'=1
    rw [slice_mass_total,Noisy.noisyLaw_total]
  · intro s
    change Noisy.tv (sliceMass (Noisy.encode e) (Noisy.noisyLaw η s))
      (sliceMass (Noisy.encode e) (Noisy.noisyLaw η (flatten (Noisy.encode e s)))) ≤ ε
    rw [he]
    simpa [Noisy.tv] using hε
  · rw [Fintype.card_pi]
    simp [register_card,node_card,←pow_mul,mul_comm n]

theorem rectangle_72 : Rectangle72 := by
  classical
  intro I _ _ X Z _ _ _ _ Y _ _ z f p hz hp hp1
  dsimp only
  let q := sliceMass (Relabel.labels z) (prodMass p)
  have hp0 : ∀ x,0 ≤ prodMass p x := fun x =>
    Finset.prod_nonneg (fun i _ => hp i (x i))
  have hq0 : ∀ x,0 ≤ q x := slice_nonneg _ _ hp0
  have hq1 : ∑ x,q x=1 := by
    unfold q
    rw [slice_mass_total,prodMass_sum]
    simp [hp1]
  have hchain := entropy_coarsening f q hq0
  have hh : (∑ y,sliceMass f q y*entropy (conditionalMass f q y)) =
      entropy q-entropy (sliceMass f q) := by linarith
  have hprod : entropy q = ∑ i,entropy (sliceMass (z i) (p i)) := by
    change entropy (sliceMass (fun x i => z i (x i)) (prodMass p))=_
    rw [separate_label_law,entropy_product]
    · intro i x; exact slice_nonneg _ _ (hp i) x
    · intro i; rw [slice_mass_total,hp1]
  refine ⟨Relabel.conditional_wyner_label_eq z hz p hp hp1 f,?_,?_,?_⟩
  · change conditionalWyner f q ≤ ∑ y,sliceMass f q y*entropy (conditionalMass f q y)
    unfold conditionalWyner
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : sliceMass f q y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left
        (wyner_le_entropy _ (conditional_nonneg f q hq0 y) (conditional_total f q y hy))
        (slice_nonneg f q hq0 y)
  · change (∑ y,sliceMass f q y*entropy (conditionalMass f q y)) =
        (∑ i,entropy (sliceMass (z i) (p i)))-entropy (sliceMass f q)
    rw [hh,hprod]
  · change (conditionalWyner f q = ∑ y,sliceMass f q y*entropy (conditionalMass f q y)) ↔ _
    rw [hh]
    exact conditional_rectangle_iff q hq0 hq1 f

end Nightfall.GSP.Manuscript
