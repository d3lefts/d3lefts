import VolumeII.Waiting
import VolumeII.Notice
import VolumeII.Obstruction
namespace VolumeII.Network
open Plant Cuts Finset
abbrev Mask := Finset Cuts.L
def atLabel (w : Cuts.Plan) : Covering.Plan :=
  fun i => ((w.filter fun x => x.2 == i).map Prod.fst).toFinset

theorem cost_atLabel (w : Cuts.Plan) : Covering.cost (atLabel w) ≤ w.length := by
  have h (i : Cuts.L) : (atLabel w i).card ≤ (labels w).count i := by
    have e : (labels w).count i = (w.filter fun x => x.2 == i).length := by
      simp [labels,List.count_eq_length_filter,List.filter_map,Function.comp_def]
    rw [e]
    simpa [atLabel] using List.toFinset_card_le ((w.filter fun x => x.2 == i).map Prod.fst)
  have g := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [total] at g
  simpa [Covering.cost,labels] using g

theorem announced_lower (w : Cuts.Plan) (s : Mask) (n : s.card = 4)
    (h : CanRecover (w.map (fire sᶜ))) : 8 ≤ w.length := by
  have haveTwo (i : L) (mi : i ∈ s) : 2 ≤ (atLabel w i).card := by
    let F := insert i sᶜ
    have k : F.card = 5 := by
      unfold F;rw [card_insert_of_notMem (by simpa),card_compl,n];rfl
    obtain ⟨j,eq⟩ := all_five F (mem_powersetCard.mpr ⟨subset_univ _,k⟩)
    by_contra! few
    obtain ⟨q,sub,card⟩ := exists_superset_card_eq
      (show (atLabel w i).card ≤ 1 by omega) (by decide)
    obtain ⟨r,rfl⟩ := card_eq_one.mp card
    apply (recovery _).mp ((wait_optimal _).mp h)
    refine ⟨j,r,?_⟩
    intro a ma hit
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma
    simp only [fire,decide_eq_true_eq,eq,F] at hit
    have d := (mem_insert.mp hit.1).resolve_right hit.2
    exact mem_singleton.mp (sub (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mp,beq_iff_eq.mpr d⟩,rfl⟩)))
  have c := sum_le_sum haveTwo
  rw [sum_const,smul_eq_mul,n] at c
  exact c.trans ((sum_le_sum_of_subset (subset_univ _)).trans (cost_atLabel w))

noncomputable def useTwice (s : Mask) : Cuts.Plan :=
  s.toList.map (fun i => (0,i)) ++ s.toList.map (fun i => (1,i))

theorem announced_upper (s live : Mask) (n : s.card = 4) (sub : s ⊆ live) :
    (useTwice s).length = 8 ∧ CanRecover ((useTwice s).map (fire liveᶜ)) := by
  refine ⟨by simp [useTwice,n],?_⟩
  rw [wait_optimal,recovery]
  rintro ⟨j,r,one⟩
  have d := card_union_add_card_inter (contacts j) s
  have u : (contacts j ∪ s).card ≤ 8 := card_le_univ _
  have l := large j
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (contacts j ∩ s).card by omega)
  obtain ⟨a,b⟩ := mem_inter.mp m
  have f (t : Fin 3) (h : t = 0 ∨ t = 1) : (t : T) = r := by
    have p : (t,i) ∈ useTwice s := by
      rcases h with rfl|rfl <;> simp [useTwice,b]
    exact one (fire liveᶜ (t,i)) (List.mem_map_of_mem p) (by simp [fire,a,sub b])
  exact (show (0:T) ≠ 1 by decide) ((f 0 (.inl rfl)).trans (f 1 (.inr rfl)).symm)

theorem announced_price :
    IsLeast {n | ∀ s : Mask, 4 ≤ s.card → ∃ w : Cuts.Plan, w.length ≤ n ∧
      CanRecover (w.map (fire sᶜ))} 8 := by
  constructor
  · intro s k
    obtain ⟨r,a,b⟩ := exists_subset_card_eq k
    obtain ⟨l,t⟩ := announced_upper r s b a
    exact ⟨_,l.le,t⟩
  · intro n h
    let s : Mask := {0,1,2,3}
    obtain ⟨w,a,b⟩ := h s (by decide)
    exact (announced_lower w s (by decide) b).trans a

theorem layout : Deadline.Layout contacts := by
  constructor <;> decide +kernel

theorem deadline252 {w : Deadline.Plan} {ticks calls : ℕ}
    (h : Deadline.Fixed w contacts ticks) (budget : Deadline.paid w ≤ calls) :
    16 ≤ calls ∧ 252 ≤ calls + ticks := Deadline.actual_charge h layout _ budget
end VolumeII.Network
