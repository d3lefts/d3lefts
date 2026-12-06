import GSPRefinement
import GSPConditional

namespace Nightfall.GSP.ProductKernel

open Nightfall.GEv6 Nightfall.GSP.Information
open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I]
variable {S Z O : I → Type} [∀ i,Fintype (S i)] [∀ i,Fintype (Z i)]
  [∀ i,DecidableEq (S i)] [∀ i,DecidableEq (Z i)]

def encode (e : (i : I) → S i → Z i) (x : Plant S) : Plant Z :=
  fun i => e i (x i)

def representative (r : (i : I) → Z i → S i) (z : Plant Z) : Plant S :=
  fun i => r i (z i)

def joint (K : A → (i : I) → Plant S → S i → ℝ)
    (a : A) (x : Plant S) : Plant S → ℝ :=
  prodMass (fun i => K a i x)

noncomputable def reduced (K : A → (i : I) → Plant S → S i → ℝ)
    (e : (i : I) → S i → Z i) (r : (i : I) → Z i → S i)
    (a : A) (z : Plant Z) : Plant Z → ℝ :=
  prodMass (fun i => sliceMass (e i) (K a i (representative r z)))

/-- Full pushforward of the original product kernel is exactly the
product of the local pushed kernels, evaluated at the representative
tuple. This is the conditional independence condition in 3.4/3.8. -/
theorem reduced_joint_push (K : A → (i : I) → Plant S → S i → ℝ)
    (e : (i : I) → S i → Z i) (r : (i : I) → Z i → S i)
    (a : A) (z : Plant Z) :
    reduced K e r a z=sliceMass (encode e) (joint K a (representative r z)) := by
  symm
  exact separate_label_law (fun i => K a i (representative r z)) e

theorem reduced_nonneg (K : A → (i : I) → Plant S → S i → ℝ)
    (e : (i : I) → S i → Z i) (r : (i : I) → Z i → S i)
    (hn : ∀ a i x u,0≤K a i x u) (a : A) (z z' : Plant Z) :
    0≤reduced K e r a z z' := by
  unfold reduced prodMass
  exact Finset.prod_nonneg (fun i _ =>
    slice_nonneg (e i) (K a i (representative r z)) (hn a i _) (z' i))

theorem reduced_total (K : A → (i : I) → Plant S → S i → ℝ)
    (e : (i : I) → S i → Z i) (r : (i : I) → Z i → S i)
    (hn : ∀ a i x,∑ u,K a i x u=1) (a : A) (z : Plant Z) :
    ∑ z',reduced K e r a z z'=1 := by
  unfold reduced
  rw [prodMass_sum]
  simp_rw [slice_mass_total,hn]
  simp

/-- Pushforward expectation, proved by a finite interchange of sums. -/
theorem push_expectation {T U : Type} [Fintype T] [Fintype U] [DecidableEq U]
    (e : T → U) (p : T → ℝ) (f : U → ℝ) :
    (∑ u,sliceMass e p u*f u)=∑ t,p t*f (e t) := by
  classical
  unfold sliceMass
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  simp

/-- The representative-sampling recursion in the proof of 3.4 is
implemented by normalized, independent local reduced kernels. -/
theorem reduced_word_law {Obs : Type} [DecidableEq Obs]
    (K : A → (i : I) → Plant S → S i → ℝ)
    (out : Plant S → Obs)
    (e : (i : I) → S i → Z i) (r : (i : I) → Z i → S i) :
    ∀ w final z,
      wordLaw (reduced K e r) (fun z => out (representative r z)) w final z =
        repLaw (joint K) out (encode e) (representative r) w final z := by
  intro w
  induction w with
  | nil =>
    intros
    rfl
  | cons ya w ih =>
    rcases ya with ⟨y,a⟩
    intro final z
    simp only [wordLaw,repLaw,ih,reduced_joint_push]
    rw [push_expectation]

theorem weak_product_realization {Obs : Type} [DecidableEq Obs]
    (K : A → (i : I) → Plant S → S i → ℝ)
    (out : Plant S → Obs)
    (e : (i : I) → S i → Z i) (r : (i : I) → Z i → S i)
    (hrep : ∀ w final x,wordLaw (joint K) out w final (representative r (encode e x)) =
      wordLaw (joint K) out w final x) :
    ∀ w final x,
      wordLaw (reduced K e r) (fun z => out (representative r z))
        w final (encode e x)=wordLaw (joint K) out w final x := by
  intro w final x
  rw [reduced_word_law]
  exact representative_word_law _ _ _ _ hrep w final x

/-- No dependency on absent edges or remote actions is introduced
by representative resampling and local pushforward. -/
theorem reduced_graph {U : I → Type}
    (K : Plant U → (i : I) → Plant S → S i → ℝ)
    (N : I → I → Prop)
    (hK : ∀ i a a' x x',a i=a' i →
      (∀ j,N i j → x j=x' j) → K a i x=K a' i x')
    (e : (i : I) → S i → Z i) (r : (i : I) → Z i → S i)
    (i : I) (a a' : Plant U) (z z' : Plant Z)
    (ha : a i=a' i) (hz : ∀ j,N i j → z j=z' j) :
    sliceMass (e i) (K a i (representative r z)) =
      sliceMass (e i) (K a' i (representative r z')) := by
  have he := hK i a a' (representative r z) (representative r z') ha
    (fun j hj => congrArg (r j) (hz j hj))
  rw [he]

/-- A deterministic record at tick zero is a function of each
contextual local class; this supplies the local decoder, rather than
requiring reconstruction of the entire microscopic tuple. -/
theorem local_record_from_context
    (K : A → Plant S → Plant S → ℝ) [∀ i,DecidableEq (O i)]
    (out : (i : I) → S i → O i)
    (i : I) (u v : S i) (b : Plant S)
    (h : ContextEq (LawEq (fun x : Plant S => fun w final =>
      wordLaw K (fun x : Plant S => fun i => out i (x i)) w final x)) i u v) :
    out i u=out i v := by
  classical
  let x := Function.update b i u
  let y := Function.update b i v
  let obsTuple := fun x : Plant S => fun j => out j (x j)
  have h' := congrFun (congrFun (h b) []) (obsTuple x)
  change (if obsTuple x=obsTuple x then (1:ℝ) else 0)=
    (if obsTuple y=obsTuple x then 1 else 0) at h'
  have he : obsTuple y=obsTuple x := by
    by_contra hn
    simp [hn] at h'
  have hval := congrFun he i
  simpa [obsTuple,x,y] using hval.symm

end Nightfall.GSP.ProductKernel

namespace Nightfall.GSP

/-- The full active trace quotient and the product of the original
strong local classes are equivalent types. This is the exact alphabet
identity of Theorem 4.1, not just its relational part. -/
noncomputable def activeQuotientEquiv {I A O : Type}
    [Fintype I] [DecidableEq I] {S : I → Type}
    (step : A → Plant S → Plant S) (out : Plant S → O) :
    Quotient (⟨TraceEq (augmented step) out,trace_equivalence _ _⟩ : Setoid (Plant S)) ≃
      ((i : I) → Class (TraceEq (augmented step) out) (trace_equivalence _ _) i) := by
  classical
  let E := TraceEq (augmented step) out
  let hE := trace_equivalence (augmented step) out
  let f := classMap E hE
  let map : Quotient (⟨E,hE⟩ : Setoid (Plant S)) → ((i : I) → Class E hE i) :=
    Quotient.lift f (fun x y h => (classMap_eq E hE x y).mpr
      ((trace_product step out x y).mp h))
  have hs : Function.Surjective map := by
    intro z
    obtain ⟨x,hx⟩ := classMap_surjective E hE z
    exact ⟨Quotient.mk _ x,hx⟩
  have hi : Function.Injective map := by
    intro x y h
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        apply Quotient.sound
        apply (trace_product step out x y).mpr
        exact (classMap_eq E hE x y).mp h
  exact Equiv.ofBijective map ⟨hi,hs⟩

theorem active_alphabet_product {I A O : Type}
    [Fintype I] [DecidableEq I] {S : I → Type}
    (step : A → Plant S → Plant S) (out : Plant S → O)
    [Fintype (Quotient (⟨TraceEq (augmented step) out,trace_equivalence _ _⟩ :
      Setoid (Plant S)))]
    [∀ i,Fintype (Class (TraceEq (augmented step) out) (trace_equivalence _ _) i)] :
    Fintype.card (Quotient (⟨TraceEq (augmented step) out,trace_equivalence _ _⟩ :
      Setoid (Plant S))) =
      ∏ i,Fintype.card (Class (TraceEq (augmented step) out) (trace_equivalence _ _) i) := by
  rw [Fintype.card_congr (activeQuotientEquiv step out),Fintype.card_pi]

end Nightfall.GSP
