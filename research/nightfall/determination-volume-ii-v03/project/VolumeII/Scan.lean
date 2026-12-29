import VolumeII.Motion
import VolumeII.Cases
namespace VolumeII.Cuts
open Finset

def scan (F s : Finset L) : W → ℕ
  | [] => 0
  | i::w => if F ⊆ insert i s then 1 + scan F {i} w else scan F (insert i s) w

theorem none_pass {F s : Finset L} (v w : W) (bad : ¬ F ⊆ s ∪ v.toFinset) :
    ∃ u, scan F s (v++w) = scan F u w := by
  induction v generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons i v ih =>
    have sub : insert i s ∪ v.toFinset = s ∪ (i::v).toFinset := by
      ext; simp
    rw [←sub] at bad
    have a : ¬ F ⊆ insert i s := fun h => bad (h.trans subset_union_left)
    simpa only [List.cons_append,scan,ite_eq_right a] using ih (s := insert i s) bad

theorem at_most_one {F : Finset L} (s : Finset L) (v w : W) (bad : ¬ F ⊆ v.toFinset) :
    ∃ u, scan F s (v++w) ≤ 1 + scan F u w := by
  induction v generalizing s with
  | nil => exact ⟨s,by simp⟩
  | cons i v ih =>
    have b : ¬ F ⊆ {i} ∪ v.toFinset := by simpa using bad
    rw [List.cons_append,scan]
    split
    · obtain ⟨u,hu⟩ := none_pass v w b
      exact ⟨u,by rw [hu]⟩
    · exact ih _ (fun h => b (h.trans subset_union_right))

theorem scan_bound (F : Finset L) (vs : List W) (s : Finset L)
    (bad : ∀ v ∈ vs, ¬ F ⊆ v.toFinset) : scan F s vs.flatten ≤ vs.length := by
  induction vs generalizing s with
  | nil => simp [scan]
  | cons v vs ih =>
    obtain ⟨u,hu⟩ := at_most_one s v vs.flatten (bad v (by simp))
    have a := ih u (fun x h => bad x (by simp [h]))
    rw [List.flatten_cons,List.length_cons]
    omega

theorem check_scan {p : ℕ} {w : W} (hp : 0 < p) (F : Finset L)
    (cert : p ≤ scan F ∅ w) (vs : List W) (e : vs.flatten = w) (len : vs.length ≤ p) :
    ∃ v ∈ vs, ∀ i ∈ F, i ∈ v := by
  by_contra! h
  have bad (v) (hv : v ∈ vs) : ¬ F ⊆ v.toFinset := by
    obtain ⟨i,hi,miss⟩ := h v hv
    exact fun a => miss (List.mem_toFinset.mp (a hi))
  subst w
  cases vs with
  | nil => simp [scan] at cert; omega
  | cons v vs =>
    obtain ⟨u,hu⟩ := none_pass (F:=F) (s:=∅) v vs.flatten (by simpa using bad v (by simp))
    have a := scan_bound F vs u (fun x hx => bad x (by simp [hx]))
    rw [List.flatten_cons,hu] at cert
    rw [List.length_cons] at len
    omega

def examplePlan (z : ℕ) : Plan := (Cases.moving[z]!).map fun (p,i) =>
  (⟨p%3,Nat.mod_lt _ (by decide)⟩,⟨(i-1)%8,Nat.mod_lt _ (by decide)⟩)

theorem all_scans {p : ℕ} {w : W} (hp : 0 < p) (cert : p ≤ scan univ ∅ w) :
    Safe p w := by
  intro vs e l F _
  obtain ⟨v,h,g⟩ := check_scan hp _ cert vs e l
  exact ⟨v,h,fun i _ => g i (mem_univ i)⟩

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
theorem schedules_0_4 (z : ℕ) (hz : z ≤ 4) : robust z (examplePlan z) := by
  intro a
  apply all_scans (Nat.succ_pos _)
  interval_cases z <;> fin_cases a <;> decide +kernel

def shortWord := omitPhase 0 (examplePlan 5)
theorem last_projection : Safe 6 (omitPhase 2 (examplePlan 5)) :=
  all_scans (by decide) (by decide +kernel)
end VolumeII.Cuts
