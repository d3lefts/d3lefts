import GSPNoisy

namespace Nightfall.GSP.Instrument
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.ProductKernel Nightfall.GSP.Noisy

noncomputable section

/-- Joint record and terminal reduced-state law, under a causal policy
that sees the entire earlier action/record transcript but not hidden state. -/
def historyLaw {A O S R : Type} [Fintype S] [DecidableEq R]
    (K : A → S → S → O → ℝ) (e : S → R)
    (policy : List (A × O) → A → ℝ) :
    List (A × O) → List (A × O) → R → S → ℝ
  | _, [], r, s => if e s = r then 1 else 0
  | h, (a,y)::w, r, s =>
      policy h a * ∑ s', K a s s' y * historyLaw K e policy (h++[(a,y)]) w r s'

/-- Section 2.1: literal joint instrument quotient iff equality of all
adaptive joint record/reduced-state laws from each microscopic state.
Necessity uses only a one-step deterministic action policy. -/
theorem instrument_quotient_iff {A O S R : Type}
    [DecidableEq A] [Fintype S] [Fintype R] [DecidableEq R]
    (K : A → S → S → O → ℝ) (Q : A → R → R → O → ℝ) (e : S → R) :
    (∀ a s y r, sliceMass e (fun s' => K a s s' y) r = Q a (e s) r y) ↔
    (∀ policy : List (A × O) → A → ℝ, ∀ h w r s,
      historyLaw K e policy h w r s =
        historyLaw Q id policy h w r (e s)) := by
  constructor
  · intro hc policy h w
    induction w generalizing h with
    | nil => intro r s; rfl
    | cons ay w ih =>
      obtain ⟨a,y⟩ := ay
      intro r s
      simp only [historyLaw, ih]
      congr 1
      rw [← push_expectation e (fun s' => K a s s' y)
        (fun r' => historyLaw Q id policy (h++[(a,y)]) w r r')]
      simp_rw [hc]
  · intro h a s y r
    let policy : List (A × O) → A → ℝ := fun _ b => if b=a then 1 else 0
    have he := h policy [] [(a,y)] r s
    simpa [historyLaw,policy,sliceMass,mul_ite] using he

/-- The same adaptive law after forgetting the final reduced state. -/
theorem instrument_transcript_preservation {A O S R : Type}
    [DecidableEq A] [Fintype S] [Fintype R] [DecidableEq R]
    (K : A → S → S → O → ℝ) (Q : A → R → R → O → ℝ) (e : S → R)
    (hc : ∀ a s y r, sliceMass e (fun s' => K a s s' y) r = Q a (e s) r y)
    (policy : List (A × O) → A → ℝ) (w : List (A × O)) (s : S) :
    (∑ r, historyLaw K e policy [] w r s) =
      ∑ r, historyLaw Q id policy [] w r (e s) := by
  exact Finset.sum_congr rfl (fun r _ =>
    (instrument_quotient_iff K Q e).mp hc policy [] w r s)

end
end Nightfall.GSP.Instrument

namespace Nightfall.GSP.PathCoupling
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Noisy

noncomputable section

/-- Fixed-length complete paths, retaining every joint reduced-state and
record outcome. A causal transition can depend on the whole past. -/
def Path (Z : Type) : ℕ → Type
  | 0 => Unit
  | t+1 => Z × Path Z t

instance {Z : Type} [Fintype Z] (t : ℕ) : Fintype (Path Z t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t ih => exact @instFintypeProd Z (Path Z t) _ ih

def pathMass {Z : Type} (K : List Z → Z → ℝ) :
    (t : ℕ) → List Z → Path Z t → ℝ
  | 0, _, _ => 1
  | t+1, h, p => K h p.1 * pathMass K t (h++[p.1]) p.2

theorem mass_nonnegative {Z : Type} (K : List Z → Z → ℝ)
    (hK : ∀ h z, 0 ≤ K h z) (t : ℕ) (h : List Z) (p : Path Z t) :
    0 ≤ pathMass K t h p := by
  induction t generalizing h with
  | zero => exact zero_le_one
  | succ t ih => exact mul_nonneg (hK h p.1) (ih _ p.2)

theorem mass_total_lower {Z : Type} [Fintype Z] (K : List Z → Z → ℝ)
    (hK : ∀ h z, 0 ≤ K h z) (c : ℝ) (hc : 0 ≤ c)
    (hrow : ∀ h, c ≤ ∑ z,K h z) (t : ℕ) (h : List Z) :
    c^t ≤ ∑ p, pathMass K t h p := by
  induction t generalizing h with
  | zero =>
    change _ ≤ ∑ _p : Unit, (1 : ℝ)
    simp [pow_zero]
  | succ t ih =>
    change c^(t+1) ≤ ∑ p : Z × Path Z t, K h p.1 * pathMass K t (h++[p.1]) p.2
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    calc
      c^(t+1) = c^t*c := pow_succ _ _
      _ ≤ c^t * ∑ z,K h z := mul_le_mul_of_nonneg_left (hrow h) (pow_nonneg hc _)
      _ = ∑ z,K h z*c^t := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih (h++[z])) (hK h z))

theorem mass_total {Z : Type} [Fintype Z] (K : List Z → Z → ℝ)
    (hrow : ∀ h, ∑ z,K h z=1) (t : ℕ) (h : List Z) :
    ∑ p,pathMass K t h p=1 := by
  induction t generalizing h with
  | zero =>
    change (∑ _p : Unit, (1 : ℝ)) = 1
    simp
  | succ t ih =>
    change (∑ p : Z × Path Z t,K h p.1*pathMass K t (h++[p.1]) p.2)=1
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum,ih,mul_one,hrow]

theorem mass_domination {Z : Type} (C K : List Z → Z → ℝ)
    (hC : ∀ h z,0≤C h z) (hK : ∀ h z,C h z≤K h z)
    (t : ℕ) (h : List Z) (p : Path Z t) :
    pathMass C t h p≤pathMass K t h p := by
  induction t generalizing h with
  | zero => exact le_refl _
  | succ t ih =>
    exact mul_le_mul (hK h p.1) (ih _ p.2) (mass_nonnegative C hC _ _ _)
      ((hC h p.1).trans (hK h p.1))

theorem tv_overlap {Z : Type} [Fintype Z] (p q : Z → ℝ)
    (hp : ∑ z,p z=1) (hq : ∑ z,q z=1) :
    tv p q = 1-∑ z,min (p z) (q z) := by
  unfold tv
  have he (z : Z) : |p z-q z|=p z+q z-2*min (p z) (q z) := by
    rcases le_total (p z) (q z) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hp,hq]
  ring

/-- Every common subdistribution survives under deterministic coarsening,
so the bound is on the actual record transcript, not only a state law. -/
theorem tv_of_common_submass {Z T : Type} [Fintype Z] [Fintype T] [DecidableEq T]
    (f : Z → T) (p q c : Z → ℝ) (hp : ∑ z,p z=1) (hq : ∑ z,q z=1)
    (hcP : ∀ z,c z≤p z) (hcQ : ∀ z,c z≤q z) :
    tv (sliceMass f p) (sliceMass f q) ≤ 1-∑ z,c z := by
  rw [tv_overlap _ _ ((slice_mass_total f p).trans hp) ((slice_mass_total f q).trans hq)]
  have h (a : T) : sliceMass f c a≤ min (sliceMass f p a) (sliceMass f q a) := by
    apply le_min
    · unfold sliceMass; exact Finset.sum_le_sum (fun z _ => by split <;> simp_all)
    · unfold sliceMass; exact Finset.sum_le_sum (fun z _ => by split <;> simp_all)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  rw [slice_mass_total] at hh
  linarith

/-- Section 8.3: uniform one-step TV error yields the exact geometric
transcript error bound, for matched initial histories and arbitrary
history-dependent common feedback. The minimum row is the common
subkernel of the maximal coupling, constructed rather than assumed. -/
theorem transcript_tv_bound {Z T : Type} [Fintype Z] [Fintype T] [DecidableEq T]
    (K Q : List Z → Z → ℝ)
    (hK : ∀ h z,0≤K h z) (hQ : ∀ h z,0≤Q h z)
    (hK1 : ∀ h,∑ z,K h z=1) (hQ1 : ∀ h,∑ z,Q h z=1)
    (ε : ℝ) (hε : ε≤1) (htv : ∀ h,tv (K h) (Q h)≤ε)
    (t : ℕ) (h : List Z) (f : Path Z t → T) :
    tv (sliceMass f (pathMass K t h)) (sliceMass f (pathMass Q t h))
      ≤ 1-(1-ε)^t := by
  let C : List Z → Z → ℝ := fun h z=>min (K h z) (Q h z)
  have hC : ∀ h z,0≤C h z := fun h z=>le_min (hK h z) (hQ h z)
  have hrow : ∀ h,1-ε≤∑ z,C h z := by
    intro h
    have he := tv_overlap (K h) (Q h) (hK1 h) (hQ1 h)
    have hh := htv h
    rw [he] at hh
    exact sub_le_comm.mp hh
  have hmass := mass_total_lower C hC (1-ε) (sub_nonneg.mpr hε) hrow t h
  have hb := tv_of_common_submass f (pathMass K t h) (pathMass Q t h) (pathMass C t h)
    (mass_total K hK1 t h) (mass_total Q hQ1 t h)
    (mass_domination C K hC (fun h z=>min_le_left _ _) t h)
    (mass_domination C Q hC (fun h z=>min_le_right _ _) t h)
  linarith

end
end Nightfall.GSP.PathCoupling
