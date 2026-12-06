import GSPStochastic

namespace Nightfall.GSP.Refinement

open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]
variable {S : I → Type} [∀ i, Fintype (S i)]

abbrev Relations (S : I → Type) := (i : I) → S i → S i → Prop

def Refines (R P : Relations S) : Prop :=
  ∀ i u v, R i u v → P i u v

def Equivalent (R : Relations S) : Prop :=
  ∀ i, Equivalence (R i)

def Saturated {Y : Type} (R : Y → Y → Prop) (T : Set Y) : Prop :=
  ∀ x y, R x y → (x∈T ↔ y∈T)

noncomputable def mass {Y : Type} [Fintype Y] (p : Y → ℝ) (T : Set Y) : ℝ := by
  classical
  exact ∑ y, if y∈T then p y else 0

/-- All events saturated by the proposed recipient equivalence can be
tested, which is equivalent to testing each individual equivalence class.
Using saturated events makes the aggregation step exact and elementary. -/
def Stable {A : Type} (K : A → (i : I) → Plant S → S i → ℝ)
    (R : Relations S) : Prop :=
  ∀ a i j u v, R j u v → ∀ b : Plant S, ∀ T : Set (S i),
    Saturated (R i) T →
    mass (K a i (Function.update b j u)) T =
      mass (K a i (Function.update b j v)) T

def recordRel {O : I → Type} (out : (i : I) → S i → O i) : Relations S :=
  fun i u v => out i u=out i v

def refine {A : Type} (K : A → (i : I) → Plant S → S i → ℝ)
    (R : Relations S) : Relations S :=
  fun j u v => R j u v ∧
    ∀ a i (b : Plant S) (T : Set (S i)), Saturated (R i) T →
      mass (K a i (Function.update b j u)) T =
        mass (K a i (Function.update b j v)) T

theorem record_equivalent {O : I → Type} (out : (i : I) → S i → O i) :
    Equivalent (recordRel out) := by
  intro i
  exact ⟨fun x => rfl,fun h => h.symm,fun h h' => h.trans h'⟩

theorem refine_equivalent {A : Type}
    (K : A → (i : I) → Plant S → S i → ℝ) (R : Relations S)
    (hR : Equivalent R) : Equivalent (refine K R) := by
  intro j
  constructor
  · intro u
    exact ⟨(hR j).refl u,by intros; rfl⟩
  · intro u v h
    refine ⟨(hR j).symm h.1,?_⟩
    intro a i b T hT
    exact (h.2 a i b T hT).symm
  · intro u v w huv hvw
    refine ⟨(hR j).trans huv.1 hvw.1,?_⟩
    intro a i b T hT
    exact (huv.2 a i b T hT).trans (hvw.2 a i b T hT)

theorem refine_le {A : Type} (K : A → (i : I) → Plant S → S i → ℝ)
    (R : Relations S) : Refines (refine K R) R :=
  fun i u v h => h.1

theorem refine_mono {A : Type} (K : A → (i : I) → Plant S → S i → ℝ)
    (R P : Relations S) (h : Refines R P) :
    Refines (refine K R) (refine K P) := by
  intro j u v huv
  refine ⟨h j u v huv.1,?_⟩
  intro a i b T hT
  exact huv.2 a i b T (fun x y hxy => hT x y (h i x y hxy))

theorem fixed_iff_stable {A : Type} (K : A → (i : I) → Plant S → S i → ℝ)
    (R : Relations S) : refine K R=R ↔ Stable K R := by
  constructor
  · intro h a i j u v huv b T hT
    have he : refine K R j u v := by rw [h]; exact huv
    exact he.2 a i b T hT
  · intro h
    funext j u v
    apply propext
    exact ⟨fun h' => h'.1,fun h' => ⟨h',fun a i b T hT =>
      h a i j u v h' b T hT⟩⟩

def iter {A O : Type} {Oloc : I → Type}
    (K : A → (i : I) → Plant S → S i → ℝ)
    (out : (i : I) → S i → Oloc i) : ℕ → Relations S
  | 0 => recordRel out
  | n+1 => refine K (iter (O := O) K out n)

/-- Each feasible relation survives every refinement round. -/
theorem stable_refines_iter {A : Type} {O : I → Type}
    (K : A → (i : I) → Plant S → S i → ℝ)
    (out : (i : I) → S i → O i)
    (R : Relations S) (hrec : Refines R (recordRel out))
    (hstable : Stable K R) :
    ∀ n, Refines R (iter (O := Unit) K out n) := by
  intro n
  induction n with
  | zero => exact hrec
  | succ n ih =>
    change Refines R (refine K (iter (O := Unit) K out n))
    intro i u v huv
    exact refine_mono K R _ ih i u v (by rw [(fixed_iff_stable K R).mpr hstable]; exact huv)

noncomputable def packed (R : Relations S) :
    Finset (Σ i : I, S i × S i) := by
  classical
  exact Finset.univ.filter (fun p => R p.1 p.2.1 p.2.2)

theorem packed_subset {R P : Relations S} (h : Refines R P) :
    packed R ⊆ packed P := by
  classical
  intro p hp
  have hp' : R p.1 p.2.1 p.2.2 := by simpa [packed] using hp
  simpa [packed] using h p.1 p.2.1 p.2.2 hp'

theorem packed_injective :
    Function.Injective (packed (S := S)) := by
  classical
  intro R P h
  funext i u v
  apply propext
  have he : (⟨i,(u,v)⟩ : Σ i : I,S i×S i)∈packed R ↔
    (⟨i,(u,v)⟩ : Σ i : I,S i×S i)∈packed P := by rw [h]
  simpa [packed] using he

/-- Finite descent proves termination without postulating an existing
coarsest partition. Each proper round deletes at least one related pair. -/
theorem refinement_stabilizes {A : Type} {O : I → Type}
    (K : A → (i : I) → Plant S → S i → ℝ)
    (out : (i : I) → S i → O i) :
    ∃ n, iter (O := Unit) K out (n+1)=iter (O := Unit) K out n := by
  classical
  by_contra h
  push_neg at h
  have hs : ∀ n, (packed (iter (O := Unit) K out (n+1))).card <
      (packed (iter (O := Unit) K out n)).card := by
    intro n
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨packed_subset (refine_le K _),?_⟩
    intro he
    exact h n (packed_injective he)
  have hb : ∀ n, (packed (iter (O := Unit) K out n)).card+n ≤
      (packed (iter (O := Unit) K out 0)).card := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have hh := hs n
      omega
  have hh := hb ((packed (iter (O := Unit) K out 0)).card+1)
  omega

theorem iter_equivalent {A : Type} {O : I → Type}
    (K : A → (i : I) → Plant S → S i → ℝ)
    (out : (i : I) → S i → O i) :
    ∀ n, Equivalent (iter (O := Unit) K out n) := by
  intro n
  induction n with
  | zero => exact record_equivalent out
  | succ n ih => exact refine_equivalent K _ ih

theorem iter_refines_record {A : Type} {O : I → Type}
    (K : A → (i : I) → Plant S → S i → ℝ)
    (out : (i : I) → S i → O i) :
    ∀ n, Refines (iter (O := Unit) K out n) (recordRel out) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ h => h
  | succ n ih => exact fun i u v h => ih i u v h.1

/-- The actual coarsest feasible tuple, obtained by refinement, not
assumed. This captures the relational core of Theorem 6.1. -/
theorem coarsest_stable {A : Type} {O : I → Type}
    (K : A → (i : I) → Plant S → S i → ℝ)
    (out : (i : I) → S i → O i) :
    ∃ R : Relations S, Equivalent R ∧ Refines R (recordRel out) ∧ Stable K R ∧
      ∀ P, Refines P (recordRel out) → Stable K P → Refines P R := by
  obtain ⟨n,hn⟩ := refinement_stabilizes K out
  refine ⟨iter (O := Unit) K out n,iter_equivalent K out n,
    iter_refines_record K out n,(fixed_iff_stable K _).mp hn,?_⟩
  intro P hp hs
  exact stable_refines_iter K out P hp hs n

/-- The quotient transition probabilities really depend only on the
encoded incoming tuple. This is the finite coordinate replacement
argument applied to the mass of a recipient event. -/
theorem stable_mass_congr {A : Type}
    (K : A → (i : I) → Plant S → S i → ℝ)
    (R : Relations S) (h : Stable K R)
    (a : A) (i : I) (T : Set (S i)) (hT : Saturated (R i) T)
    (x y : Plant S) (hxy : ProductRel R x y) :
    mass (K a i x) T=mass (K a i y) T := by
  let E : Plant S → Plant S → Prop := fun x y =>
    mass (K a i x) T=mass (K a i y) T
  have he : Equivalence E := ⟨fun x => rfl,fun h' => h'.symm,fun h' h'' => h'.trans h''⟩
  apply context_product I S E he
  intro j b
  exact h a i j (x j) (y j) (hxy j) b T hT

def localSetoid (R : Relations S) (hR : Equivalent R) (i : I) : Setoid (S i) :=
  ⟨R i,hR i⟩

def label (R : Relations S) (hR : Equivalent R) (i : I) (x : S i) :
    Quotient (localSetoid R hR i) := Quotient.mk _ x

theorem class_event_saturated (R : Relations S) (hR : Equivalent R) (i : I)
    (z : Quotient (localSetoid R hR i)) :
    Saturated (R i) {x | label R hR i x=z} := by
  intro x y h
  have he : label R hR i x=label R hR i y := Quotient.sound h
  simp only [Set.mem_setOf_eq,he]

/-- The coarsest relation minimizes each local alphabet among all feasible
surjective encoders. The finite quotient is not merely an abstract relation. -/
theorem quotient_card_lower {Z : I → Type} [∀ i, Fintype (Z i)]
    (R : Relations S) (hR : Equivalent R) (e : (i : I) → S i → Z i)
    (he : ∀ i, Function.Surjective (e i))
    (href : ∀ i u v, e i u=e i v → R i u v) (i : I)
    [Fintype (Quotient (localSetoid R hR i))] :
    Fintype.card (Quotient (localSetoid R hR i))≤Fintype.card (Z i) := by
  classical
  let r : Z i → S i := fun z => Classical.choose (he i z)
  have hr : ∀ z, e i (r z)=z := fun z => Classical.choose_spec (he i z)
  apply Fintype.card_le_of_surjective (fun z => label R hR i (r z))
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    refine ⟨e i x,?_⟩
    exact Quotient.sound (href i _ _ (hr _))

/-- A local output distribution pushed to a finite alphabet remains
normalized. The proof uses only a finite partition of the sample space. -/
noncomputable def push {Y Z : Type} [Fintype Y] (e : Y → Z) (p : Y → ℝ)
    (z : Z) : ℝ := mass p {y | e y=z}

theorem push_nonnegative {Y Z : Type} [Fintype Y] (e : Y → Z) (p : Y → ℝ)
    (hp : ∀ y,0≤p y) (z : Z) : 0≤push e p z := by
  classical
  unfold push mass
  exact Finset.sum_nonneg (fun y _ => by split_ifs <;> simp [hp])

theorem push_sum {Y Z : Type} [Fintype Y] [Fintype Z] (e : Y → Z) (p : Y → ℝ) :
    (∑ z, push e p z)=∑ y,p y := by
  classical
  unfold push mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  simp

theorem push_class_congr {A : Type}
    (K : A → (i : I) → Plant S → S i → ℝ)
    (R : Relations S) (hR : Equivalent R) (hstable : Stable K R)
    (a : A) (i : I) (x y : Plant S)
    (hxy : ∀ j,label R hR j (x j)=label R hR j (y j))
    (z : Quotient (localSetoid R hR i)) :
    push (label R hR i) (K a i x) z=push (label R hR i) (K a i y) z := by
  exact stable_mass_congr K R hstable a i _ (class_event_saturated R hR i z)
    x y (fun j => Quotient.exact (hxy j))

end Nightfall.GSP.Refinement
