import GEAffineTaskDimension

/-! The exact finite maximization over sets of original scalar read labels.
Every adaptive realized path contributes one feasible set; every feasible
set is realized by a fixed nonadaptive tree. -/
namespace Nightfall.PaperVIIAffinePosterior
open Finset
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [DecidableEq V]

def pathLabels (t : Tree K V) (s : Secret K V) : Finset V :=
  ((trace t s).map Prod.fst).toFinset

theorem path_labels_span (t : Tree K V) (s : Secret K V) :
    pathSpan t s = Submodule.span K (pathLabels t s : Set V) := by
  have he : (↑(pathLabels t s) : Set V) = {a | ∃ b, (a,b) ∈ trace t s} := by
    ext a
    constructor
    · intro ha
      have hm : a ∈ (trace t s).map Prod.fst := List.mem_toFinset.mp ha
      obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
      exact ⟨p.2, by simpa only [← he, Prod.eta] using hp⟩
    · rintro ⟨b,hb⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a,b),hb,rfl⟩)
  unfold pathSpan
  rw [he]

theorem path_labels_card (t : Tree K V) (s : Secret K V) :
    (pathLabels t s).card ≤ (trace t s).length := by
  unfold pathLabels
  simpa using List.toFinset_card_le ((trace t s).map Prod.fst)

def fixedReadTree : List V → Tree K V
  | [] => .leaf
  | a :: l => .query a (fun _ => fixedReadTree l)

theorem fixed_read_trace_labels (l : List V) (s : Secret K V) :
    (trace (fixedReadTree l) s).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [fixedReadTree,trace,ih]

theorem fixed_read_trace_length (l : List V) (s : Secret K V) :
    (trace (fixedReadTree l) s).length = l.length := by
  have h := congrArg List.length (fixed_read_trace_labels l s)
  simpa using h

theorem fixed_read_path_labels (J : Finset V) (s : Secret K V) :
    pathLabels (fixedReadTree J.toList) s = J := by
  unfold pathLabels
  rw [fixed_read_trace_labels]
  simp

def ReadSetBudget (R : Finset V) (q : ℕ) (t : Tree K V) : Prop :=
  ∀ s : Secret K V, pathLabels t s ⊆ R ∧ (trace t s).length ≤ q

theorem fixed_set_budget (R J : Finset V) (q : ℕ) (hJ : J ⊆ R) (hc : J.card ≤ q) :
    ReadSetBudget R q (fixedReadTree J.toList : Tree K V) := by
  intro s
  rw [fixed_read_path_labels,fixed_read_trace_length]
  simpa using And.intro hJ hc

def feasibleReadSets (R : Finset V) (q : ℕ) : Finset (Finset V) :=
  R.powerset.filter (fun J => J.card ≤ q)

noncomputable def intersectionRank (W : Submodule K V) (J : Finset V) : ℕ :=
  Module.finrank K (W ⊓ Submodule.span K (J : Set V) : Submodule K V)

noncomputable def bestIntersectionRank (W : Submodule K V) (R : Finset V) (q : ℕ) : ℕ :=
  (feasibleReadSets R q).sup (intersectionRank W)

theorem feasible_read_set_iff (R J : Finset V) (q : ℕ) :
    J ∈ feasibleReadSets R q ↔ J ⊆ R ∧ J.card ≤ q := by
  simp [feasibleReadSets]

theorem intersection_rank_le_best (W : Submodule K V) (R J : Finset V) (q : ℕ)
    (hJ : J ⊆ R) (hc : J.card ≤ q) :
    intersectionRank W J ≤ bestIntersectionRank W R q := by
  unfold bestIntersectionRank
  exact Finset.le_sup ((feasible_read_set_iff R J q).mpr ⟨hJ,hc⟩)

theorem best_intersection_attained (W : Submodule K V) (R : Finset V) (q : ℕ) :
    ∃ J : Finset V, J ⊆ R ∧ J.card ≤ q ∧
      intersectionRank W J = bestIntersectionRank W R q := by
  have hn : (feasibleReadSets R q).Nonempty := ⟨∅,by simp [feasibleReadSets]⟩
  obtain ⟨J,hJ,hmax⟩ := Finset.exists_max_image (feasibleReadSets R q) (intersectionRank W) hn
  obtain ⟨hs,hc⟩ := (feasible_read_set_iff R J q).mp hJ
  refine ⟨J,hs,hc,le_antisymm (intersection_rank_le_best W R J q hs hc) ?_⟩
  exact Finset.sup_le hmax

theorem adaptive_intersection_bound (W : Submodule K V) (R : Finset V) (q : ℕ)
    (t : Tree K V) (ht : ReadSetBudget R q t) (s : Secret K V) :
    Module.finrank K (W ⊓ pathSpan t s : Submodule K V) ≤ bestIntersectionRank W R q := by
  rw [path_labels_span t s]
  exact intersection_rank_le_best W R (pathLabels t s) q (ht s).1
    ((path_labels_card t s).trans (ht s).2)

theorem fixed_intersection_attains (W : Submodule K V) (R : Finset V) (q : ℕ) :
    ∃ J : Finset V, J ⊆ R ∧ J.card ≤ q ∧
      ReadSetBudget R q (fixedReadTree J.toList : Tree K V) ∧
      ∀ s : Secret K V, Module.finrank K
        (W ⊓ pathSpan (fixedReadTree J.toList) s : Submodule K V) =
          bestIntersectionRank W R q := by
  obtain ⟨J,hJ,hc,he⟩ := best_intersection_attained W R q
  refine ⟨J,hJ,hc,fixed_set_budget R J q hJ hc,?_⟩
  intro s
  rw [path_labels_span, fixed_read_path_labels]
  exact he

end Nightfall.PaperVIIAffinePosterior
