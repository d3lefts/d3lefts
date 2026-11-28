import WeightedSpectralSimulation

/-! Local-sum degree on the actual binary field cube. The actual compiled
QueryTree, not an abstract tree-degree premise, supplies the degree bound.
Truncation handles pathwise query bounds even for unreachable branches. -/
set_option maxHeartbeats 8000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

inductive LocalDegree (k : ℕ) : (Word ι → ℝ) → Prop
  | atom (S : Finset ι) (hS : S.card ≤ k) (f : Word ι → ℝ)
      (h : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : LocalDegree k f
  | add {f g : Word ι → ℝ} (hf : LocalDegree k f) (hg : LocalDegree k g) :
      LocalDegree k (fun x => f x + g x)

theorem local_mono {k l : ℕ} (hkl : k ≤ l) {f : Word ι → ℝ}
    (hf : LocalDegree k f) : LocalDegree l f := by
  induction hf with
  | atom S hS f h => exact LocalDegree.atom S (hS.trans hkl) f h
  | add hf hg ihf ihg => exact LocalDegree.add ihf ihg

theorem local_const (a : ℝ) : LocalDegree (ι := ι) 0 (fun _ => a) :=
  LocalDegree.atom ∅ (by simp) _ (by intros; rfl)

theorem local_mul_atom {k l : ℕ} (S : Finset ι) (hS : S.card ≤ k)
    (f : Word ι → ℝ) (hdep : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    {g : Word ι → ℝ} (hg : LocalDegree l g) :
    LocalDegree (k+l) (fun x => f x * g x) := by
  induction hg with
  | atom T hT g hdep' =>
      apply LocalDegree.atom (S ∪ T) ((Finset.card_union_le _ _).trans (Nat.add_le_add hS hT))
      intro x y hxy
      rw [hdep x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
          hdep' x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]
  | @add g h hg hh ihg ihh =>
      convert LocalDegree.add ihg ihh using 1
      funext x
      ring

theorem local_mul {k l : ℕ} {f g : Word ι → ℝ}
    (hf : LocalDegree k f) (hg : LocalDegree l g) :
    LocalDegree (k+l) (fun x => f x * g x) := by
  induction hf with
  | atom S hS f hdep => exact local_mul_atom S hS f hdep hg
  | @add f h hf hh ihf ihh =>
      convert LocalDegree.add ihf ihh using 1
      funext x
      ring

theorem local_scale {k : ℕ} {f : Word ι → ℝ} (hf : LocalDegree k f) (a : ℝ) :
    LocalDegree k (fun x => a*f x) := by
  simpa using (local_mul (local_const (ι := ι) a) hf)

theorem local_sum {J : Type*} (F : Finset J) (f : J → Word ι → ℝ) (k : ℕ)
    (hf : ∀ j ∈ F, LocalDegree k (f j)) :
    LocalDegree k (fun x => ∑ j ∈ F, f j x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using local_mono (Nat.zero_le k) (local_const (ι := ι) 0)
  | @insert j S hj ih =>
    have h1 := hf j (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert LocalDegree.add h1 h2 using 1
    funext x
    simp [Finset.sum_insert,hj]

theorem local_poly (a : Coeff ι) (d : ℕ) (hd : degreeLE a d) :
    LocalDegree d (poly a) := by
  classical
  unfold poly
  apply local_sum univ _ d
  intro S _
  by_cases hS : S.card ≤ d
  · apply LocalDegree.atom S hS
    intro x y hxy
    have he : dot (indicator S) x=dot (indicator S) y := by
      unfold dot
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · rw [hxy i hi]
      · simp [indicator,hi]
    simp [character,he]
  · have hz := hd S (Nat.lt_of_not_ge hS)
    simpa [hz] using local_mono (Nat.zero_le d) (local_const (ι := ι) 0)

noncomputable def bitIndicator (i : ι) (b : K) (x : Word ι) : ℝ :=
  if x i = b then 1 else 0

theorem local_indicator (i : ι) (b : K) : LocalDegree 1 (bitIndicator i b) := by
  apply LocalDegree.atom {i} (by simp)
  intro x y h
  have he := h i (by simp)
  simp [bitIndicator,he]

namespace QueryTree

noncomputable def budgetEval (F : ℝ → ℝ) : ℕ → QueryTree ι → Word ι → ℝ
  | 0,.leaf v,_ => F v
  | 0,.node _ _,_ => 0
  | _+1,.leaf v,_ => F v
  | q+1,.node i b,x => budgetEval F q (b (x i)) x

theorem budgetEval_correct (F : ℝ→ℝ) (q : ℕ) (T : QueryTree ι) (x : Word ι)
    (hq : T.queries x ≤ q) : budgetEval F q T x=F (T.eval x) := by
  induction q generalizing T with
  | zero =>
    cases T with
    | leaf v => rfl
    | node i b => simp [queries] at hq
  | succ q ih =>
    cases T with
    | leaf v => rfl
    | node i b =>
      change budgetEval F q (b (x i)) x=F ((b (x i)).eval x)
      apply ih
      simp only [queries] at hq
      omega

theorem local_budgetEval (F : ℝ→ℝ) (q : ℕ) (T : QueryTree ι) :
    LocalDegree q (budgetEval F q T) := by
  classical
  induction q generalizing T with
  | zero =>
    cases T with
    | leaf v => exact local_const (F v)
    | node i b => exact local_const 0
  | succ q ih =>
    cases T with
    | leaf v => exact local_mono (Nat.zero_le _) (local_const (F v))
    | node i b =>
      have h (z : K) : LocalDegree (q+1)
          (fun x => bitIndicator i z x*budgetEval F q (b z) x) := by
        simpa [Nat.add_comm] using local_mul (local_indicator i z) (ih (b z))
      have hs := local_sum (univ : Finset K) _ (q+1) (fun z _ => h z)
      have he : (fun x => ∑ z : K,bitIndicator i z x*budgetEval F q (b z) x) =
          budgetEval F (q+1) (.node i b) := by
        funext x
        rw [Finset.sum_eq_single (x i)]
        · simp [bitIndicator,budgetEval]
        · intro z _ hz
          simp [bitIndicator,Ne.symm hz]
        · simp
      rwa [he] at hs

theorem local_eval_transform (F : ℝ→ℝ) (T : QueryTree ι) (q : ℕ)
    (hq : ∀ x,T.queries x ≤ q) :
    LocalDegree q (fun x => F (T.eval x)) := by
  have h := local_budgetEval F q T
  have he : budgetEval F q T = fun x => F (T.eval x) :=
    funext fun x => budgetEval_correct F q T x (hq x)
  rwa [he] at h

end QueryTree

theorem local_squared_loss (a : Coeff ι) (d Q : ℕ) (hd : degreeLE a d)
    (T : QueryTree ι) (hQ : ∀ x,T.queries x ≤ Q) :
    LocalDegree (max (2*d) (d+Q)) (fun x => (poly a x-T.eval x)^2) := by
  let k := max (2*d) (d+Q)
  have hf := local_poly a d hd
  have ht : LocalDegree Q T.eval := by
    simpa using T.local_eval_transform (fun v => v) Q hQ
  have h1 : d+d ≤ k := by dsimp [k]; omega
  have h2 : d+Q ≤ k := Nat.le_max_right _ _
  have h3 : Q ≤ k := by dsimp [k]; omega
  have hff := local_mono h1 (local_mul hf hf)
  have hft := local_mono h2 (local_scale (local_mul hf ht) (-2))
  have htt := local_mono h3 (T.local_eval_transform (fun v => v^2) Q hQ)
  change LocalDegree k _
  convert LocalDegree.add (LocalDegree.add hff hft) htt using 1
  funext x
  ring

def LowDegreeDiscrepancy (p q : Word ι → ℝ) (k : ℕ) (eta : ℝ) : Prop :=
  ∀ g : Word ι → ℝ, LocalDegree k g → (∀ x,0 ≤ g x ∧ g x ≤ 1) →
    |(∑ x,p x*g x)-(∑ x,q x*g x)| ≤ eta

theorem tree_loss_transfer (a : Coeff ι) (d Q : ℕ) (hd : degreeLE a d)
    (T : QueryTree ι) (hQ : ∀ x,T.queries x ≤ Q)
    (hfb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1)
    (htb : ∀ x,0 ≤ T.eval x ∧ T.eval x ≤ 1)
    (p q : Word ι → ℝ) (tau eta : ℝ)
    (hproxy : ∑ x,q x*(poly a x-T.eval x)^2 ≤ tau)
    (hdisc : LowDegreeDiscrepancy p q (max (2*d) (d+Q)) eta) :
    ∑ x,p x*(poly a x-T.eval x)^2 ≤ tau+eta := by
  have hb (x : Word ι) : 0 ≤ (poly a x-T.eval x)^2 ∧ (poly a x-T.eval x)^2 ≤ 1 := by
    have h1 := hfb x
    have h2 := htb x
    have hl : -1 ≤ poly a x-T.eval x := by linarith [h1.1,h2.2]
    have hu : poly a x-T.eval x ≤ 1 := by linarith [h1.2,h2.1]
    exact ⟨sq_nonneg _, by nlinarith [mul_nonneg (sub_nonneg.mpr hu)
      (by linarith : 0 ≤ 1+(poly a x-T.eval x))]⟩
  have h := hdisc _ (local_squared_loss a d Q hd T hQ) hb
  have hh := (le_abs_self _).trans h
  linarith

#print axioms local_poly
#print axioms QueryTree.budgetEval_correct
#print axioms QueryTree.local_eval_transform
#print axioms local_squared_loss
#print axioms tree_loss_transfer
end Nightfall.AdaptiveSpectralRestoration
