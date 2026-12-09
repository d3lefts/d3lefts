import GESlowLeakSeparatorGreedyStep
import PaperVIStageBudget

namespace Nightfall.GEv6
open Finset Nightfall.PaperVI Nightfall.Route1Polylog Nightfall.HilbertAdaptiveDrift
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Mixture
open Nightfall.ProductSpace.Transfer Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Influence
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]

/-- Weighted Jensen directly on the actual adaptive-tree frontier. -/
private theorem separator_frontier_cauchy {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    (P : T → I → A → ℝ) (S : Posterior I A T → Prop)
    (pres : ∀ s j b, S s → j ∉ s.read → S (child P s j b))
    (F G H : Posterior I A T → ℝ)
    (hG : ∀ s, S s → 0 ≤ G s) (hH : ∀ s, S s → 0 ≤ H s)
    (hF : ∀ s, S s → (F s)^2 ≤ G s*H s)
    (s : Posterior I A T) (t : DTree I A) (hs : S s) (ht : legal P s t) :
    (frontier P F s t)^2 ≤ frontier P G s t * frontier P H s t := by
  induction t generalizing s with
  | leaf => exact hF s hs
  | node j ts ih =>
    obtain ⟨hj,hj'⟩ := ht
    change (∑ b,frontier P F (child P s j b) (ts b))^2 ≤
      (∑ b,frontier P G (child P s j b) (ts b)) * (∑ b,frontier P H (child P s j b) (ts b))
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := (univ : Finset A))
      (fun b _ => frontier_nonneg P S pres G hG _ _ (pres s j b hs hj) (hj' b))
      (fun b _ => frontier_nonneg P S pres H hH _ _ (pres s j b hs hj) (hj' b))
      (fun b _ => ih b _ (pres s j b hs hj) (hj' b))

/-- Original product oracle, with each step a genuinely paid read. The
one-point latent is used only to reuse the actual transcript accounting. -/
theorem separator_quadratic_product_schedule
    (p : I → A → ℝ) (hp0 : ∀ i a,0 ≤ p i a) (hp1 : ∀ i,∑ a,p i a=1)
    (f : (I → A) → ℝ) (B η : ℝ) (hB : 0 < B) (hη : 0 < η)
    (hf : ∀ x, |f x| ≤ B) (hd : HasProdDegreeLE f 2) :
    ∃ t : DTree I A,
      (∀ x,t.queries x ≤ ⌈(4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2)/η⌉₊) ∧
      (∑ x,prodMass p x*(f x-t.eval x)^2)≤η := by
  classical
  let P : Unit → I → A → ℝ := fun _ => p
  let w : Unit → ℝ := fun _ => 1
  let s₀ : Posterior I A Unit := ⟨∅,w,f⟩
  let C : ℝ := 4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2
  have hC : 0 < C := by dsimp [C]; positivity
  let S : Posterior I A Unit → Prop := fun s =>
    0 ≤ s.weight () ∧ (∀ j ∈ s.read, Inv s.target j) ∧
    (∀ x, |s.target x| ≤ B) ∧ HasProdDegreeLE s.target 2
  have hs₀ : S s₀ := by
    refine ⟨zero_le_one,?_,hf,hd⟩
    simp [s₀]
  have hpres (s : Posterior I A Unit) (j : I) (b : A) (hs : S s) (hj : j ∉ s.read) :
      S (child P s j b) := by
    refine ⟨mul_nonneg hs.1 (hp0 j b),?_,fun x => hs.2.2.1 _,deg_sect hs.2.2.2 j b⟩
    intro k hk
    rcases mem_insert.mp hk with h | h
    · subst k
      exact inv_sect_self s.target j b
    · exact inv_sect (hs.2.1 k h) j (fun e => hj (e ▸ h)) b
  let valid := fun (s : Posterior I A Unit) (j : I) =>
    j ∉ s.read ∧ (∑ a,p j a*Itot p (sect s.target j a)) ≤
      Itot p s.target-(Itot p s.target)^2/C
  let pick := fun (s : Posterior I A Unit) =>
    if h : ∃ j,valid s j then some h.choose else none
  have hpick (s : Posterior I A Unit) (j : I) (hs : S s) (h : pick s = some j) :
      valid s j := by
    dsimp only [pick] at h
    split at h
    next hx => exact (Option.some.inj h) ▸ hx.choose_spec
    next => contradiction
  have hchoose (s : Posterior I A Unit) (j : I) (hs : S s) (h : pick s = some j) :
      j ∉ s.read := (hpick s j hs h).1
  let E := fun (s : Posterior I A Unit) => s.weight ()*Itot p s.target
  let H := fun (s : Posterior I A Unit) => s.weight ()*(Itot p s.target)^2
  have hIt (g : (I → A) → ℝ) : 0 ≤ Itot p g :=
    sum_nonneg fun j _ => pinfl_nonneg p hp0 g j
  have hH (s : Posterior I A Unit) (hs : S s) : 0 ≤ H s := mul_nonneg hs.1 (sq_nonneg _)
  have hmass (s : Posterior I A Unit) : PaperVI.mass s = s.weight () := by simp [PaperVI.mass,Vs]
  have hrisk (s : Posterior I A Unit) (hs : S s) : risk P s ≤ E s := by
    have he : risk P s = s.weight ()*pvar p s.target := by
      by_cases hw : s.weight ()=0
      · simp [risk,mvar,Ex,hw]
      · have hmean : mmean P s.weight s.target = pexp p s.target := by
          unfold mmean
          simp only [Ex,Vs,Fintype.sum_unique,P]
          exact mul_div_cancel_left₀ _ hw
        simp [risk,mvar,Ex,hmean,P,pexp,pvar]
    rw [he]
    exact mul_le_mul_of_nonneg_left (separator_product_variance_le_energy p hp0 hp1 s.target) hs.1
  have hlocal (s : Posterior I A Unit) (hs : S s) :
      (match pick s with | none => E s | some j => ∑ a,E (child P s j a)) ≤ E s-(1/C)*H s := by
    cases h : pick s with
    | none =>
      have hzero : Itot p s.target=0 := by
        by_contra hz
        have hpos : 0 < Itot p s.target := lt_of_le_of_ne (hIt _) (Ne.symm hz)
        have hV : ∃ j,valid s j := separator_quadratic_product_greedy_step p hp0 hp1
          s.target B hB hs.2.2.1 hs.2.2.2 s.read hs.2.1 hpos
        simp [pick,hV] at h
      simp [E,H,hzero]
    | some j =>
      have hj := (hpick s j hs h).2
      have ha := mul_le_mul_of_nonneg_left hj hs.1
      rw [Finset.mul_sum] at ha
      simp only [E,H,child,upd,P]
      convert ha using 1 <;> ring
  let T : ℕ → DTree I A :=
    Nat.rec (.leaf (mmean P s₀.weight f) false) (fun _ t => extend P pick s₀ t)
  have hleg (n : ℕ) : legal P s₀ (T n) := by
    induction n with
    | zero => rfl
    | succ n ih => exact extend_legal P S hpres pick hchoose s₀ (T n) hs₀ ih
  have hq (n : ℕ) (x : I → A) : (T n).queries x≤n := by
    induction n with
    | zero => simp [T,DTree.queries]
    | succ n ih => exact (extend_queries P pick s₀ (T n) x).trans (Nat.add_le_add_right ih 1)
  let e := fun n => frontier P E s₀ (T n)
  have he0 (n : ℕ) : 0 ≤ e n :=
    frontier_nonneg P S hpres E (fun s hs => mul_nonneg hs.1 (hIt _)) s₀ _ hs₀ (hleg n)
  have hstep (n : ℕ) : e (n+1) ≤ e n-(1/C)*(e n)^2 := by
    have h := extend_cost_le P S hpres pick E (fun s => E s-(1/C)*H s)
      hlocal s₀ (T n) hs₀ (hleg n)
    have hsub : frontier P (fun s => E s-(1/C)*H s) s₀ (T n) =
        e n-(1/C)*frontier P H s₀ (T n) := by
      simp_rw [sub_eq_add_neg, ← neg_mul, frontier_add, frontier_smul, e]
    rw [hsub] at h
    have hJ := separator_frontier_cauchy P S hpres E PaperVI.mass H
      (fun s hs => by rw [hmass]; exact hs.1) hH
      (fun s _ => by rw [hmass]; dsimp [E,H]; exact le_of_eq (by ring))
      s₀ (T n) hs₀ (hleg n)
    rw [frontier_mass P (fun _ => hp1),hmass,show s₀.weight () = 1 from rfl,one_mul] at hJ
    exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hJ (by positivity)) _)
  let q := ⌈C/η⌉₊
  have hk : C≤(q:ℝ)*η := (div_le_iff₀ hη).1 (Nat.le_ceil _)
  have hk' : 1≤(q:ℝ)*(1/C)*η := by
    calc
      1 ≤ ((q:ℝ)*η)/C := (le_div_iff₀ hC).2 (by simpa only [one_mul] using hk)
      _ = _ := by ring
  have hq' := hard_budget_from_quadratic_drift e (1/C) η (by positivity) hη he0 hstep q hk'
  have hterminal := frontier_mono P S hpres (risk P) E hrisk s₀ (T q) hs₀ (hleg q)
  rw [frontier_risk_exact P (fun _ => hp1) s₀ (T q) (hleg q)] at hterminal
  exact ⟨T q,hq q,by simpa [Ex,P,w,s₀,pexp] using hterminal.trans hq'⟩

end
end Nightfall.GEv6
