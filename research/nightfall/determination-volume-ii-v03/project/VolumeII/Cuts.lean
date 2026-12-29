import VolumeII.Base
/-! Chapter 20. A partition is a list of consecutive pieces. Padding by
empty pieces is harmless. Every five-set is an installed contact set. -/
namespace VolumeII.Cuts
open Finset
abbrev L := Fin 8
abbrev W := List L
def Full (w : W) := ∀ x : L, x ∈ w
def Safe (p : ℕ) (w : W) := ∀ parts : List W, parts.flatten = w → parts.length ≤ p →
  ∀ F : Finset L, F.card = 5 → ∃ v ∈ parts, ∀ x ∈ F, x ∈ v

theorem total (w : W) : ∑ i, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,ih]
    simp

theorem full_size {w : W} (h : Full w) : 8 ≤ w.length := by
  rw [←total]
  have a := sum_le_sum (s := (univ : Finset L)) (f := fun _ => 1)
    (g := fun i => w.count i) (fun i _ => List.count_pos_iff.mpr (h i))
  simpa [L] using a

theorem exactly_once {w : W} (h : Full w) (l : w.length = 8) (x : L) : w.count x = 1 := by
  have a := sum_le_sum (s := (univ : Finset L).erase x) (f := fun _ => 1)
    (g := fun i => w.count i) (fun i _ => List.count_pos_iff.mpr (h i))
  have b := sum_erase_add univ (fun i => w.count i) (mem_univ x)
  rw [total,l] at b
  have c : 7 ≤ ∑ i ∈ univ.erase x, w.count i := by simpa [card_erase_of_mem,L] using a
  have d := List.count_pos_iff.mpr (h x)
  omega

noncomputable def missed (v : W) : L := by
  classical
  exact if h : ∃ x, x ∉ v then h.choose else 0

theorem omitted (v : W) (h : ¬ Full v) : missed v ∉ v := by
  unfold Full at h
  push Not at h
  simp only [missed,dite_eq_left h]
  exact h.choose_spec

theorem interval_test {w : W} {p : ℕ} (hp : p ≤ 5) :
    Safe p w ↔ ∀ vs : List W, vs.flatten = w → vs.length ≤ p → ∃ v ∈ vs, Full v := by
  constructor
  · intro h vs e l
    by_contra! hn
    have a : (vs.toFinset.image missed).card ≤ 5 :=
      card_image_le.trans (List.toFinset_card_le _ |>.trans (l.trans hp))
    obtain ⟨F,hF,k⟩ := exists_superset_card_eq a (by decide)
    obtain ⟨v,b,c⟩ := h vs e l F k
    exact omitted v (hn v b) (c _ (hF (mem_image_of_mem _ (List.mem_toFinset.mpr b))))
  · intro h vs e l F _
    obtain ⟨v,b,c⟩ := h vs e l
    exact ⟨v,b,fun i _ => c i⟩

theorem split7 (p : ℕ) (w : W) (h : w.length ≤ 7*p) :
    ∃ vs : List W, vs.flatten = w ∧ vs.length = p ∧ ∀ v ∈ vs, v.length ≤ 7 := by
  induction p generalizing w with
  | zero =>
    simp at h
    exact ⟨[],by simp [h]⟩
  | succ p ih =>
    obtain ⟨vs,e,l,k⟩ := ih (w.drop 7) (by rw [List.length_drop]; omega)
    refine ⟨w.take 7 :: vs,by simp [e],by simp [l],?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|m
    · simp
    · exact k _ m

theorem retained {p : ℕ} {w : W} (h : Safe p w) (hp : p ≤ 5) : 7*p+1 ≤ w.length := by
  by_contra! a
  obtain ⟨vs,e,l,k⟩ := split7 p w (by omega)
  obtain ⟨v,b,c⟩ := (interval_test hp).mp h vs e l.le
  have := k v b
  have := full_size c
  omega

theorem hits (vs : List W) (i : L) :
    (vs.filter (fun v => decide (i ∈ v))).length ≤ vs.flatten.count i := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    by_cases h : i ∈ v
    · have a := List.count_pos_iff.mpr h
      simp [h,List.count_append]; omega
    · simp [h,List.count_eq_zero.mpr h,ih]

theorem short_projection {w : W} (h : Safe 6 w) (l : w.length ≤ 42) (i : L) :
    5 ≤ w.count i := by
  by_contra! a
  obtain ⟨vs,e,n,k⟩ := split7 6 w l
  let us := vs.filter (fun v => decide (i ∈ v))
  have bound : us.length ≤ 4 := (hits vs i).trans (by rw [e]; omega)
  have c := card_insert_le i (us.toFinset.image missed)
  have b : (insert i (us.toFinset.image missed)).card ≤ 5 := by
    have s := (card_image_le (f := missed) (s := us.toFinset)).trans (List.toFinset_card_le _)
    omega
  obtain ⟨F,inc,sz⟩ := exists_superset_card_eq b (by decide)
  obtain ⟨v,m,all⟩ := h vs e n.le F sz
  have hi := all i (inc (mem_insert_self ..))
  have mv : v ∈ us.toFinset := by simp [us,m,hi]
  have miss := all _ (inc (mem_insert_of_mem (mem_image_of_mem missed mv)))
  exact omitted v (fun hf => (by have := k v m; have := full_size hf; omega)) miss

theorem long6 {w : W} (h : Safe 6 w) : 40 ≤ w.length := by
  by_cases hl : w.length ≤ 42
  · have a := sum_le_sum (s := (univ : Finset L)) (fun i _ => short_projection h hl i)
    rw [total] at a
    simpa [L] using a
  · omega

theorem tight_three {w : W} (h : Safe 3 w) (l : w.length = 22) (i : L) :
    w.count i ≤ 3 := by
  let a := w.take 7
  let b := (w.drop 7).take 1
  let c := (w.drop 8).take 6
  let d := (w.drop 14).take 1
  let e := w.drop 15
  have ha : a.length = 7 := by simp [a,l]
  have hb : b.length = 1 := by simp [b,l]
  have hc : c.length = 6 := by simp [c,l]
  have hd : d.length = 1 := by simp [d,l]
  have he : e.length = 7 := by simp [e,l]
  have eq : a ++ b ++ c ++ d ++ e = w := by
    simp only [List.append_assoc]
    have s (k j : ℕ) : (w.drop k).take j ++ w.drop (k+j) = w.drop k := by
      rw [← List.drop_drop,List.take_append_drop]
    rw [show d ++ e = w.drop 14 from s 14 1, show c ++ w.drop 14 = w.drop 8 from s 8 6,
        show b ++ w.drop 8 = w.drop 7 from s 7 1,List.take_append_drop]
  have piece (vs : List W) (e' : vs.flatten = w) (n : vs.length ≤ 3) (x : W)
      (hx : x.length = 8) (others : ∀ v ∈ vs, v ≠ x → v.length ≤ 7) : x.count i = 1 := by
    obtain ⟨v,bv,f⟩ := (interval_test (by decide : 3 ≤ 5)).mp h vs e' n
    have z := full_size f
    have vx : v = x := by by_contra ne; have := others v bv ne; omega
    exact exactly_once (vx ▸ f) hx i
  have f := piece [a++b,c++d,e] (by simpa [List.append_assoc] using eq)
    (by simp) (a++b) (by simp [ha,hb]) (by simp [hc,hd,he])
  have g := piece [a,b++c++d,e] (by simpa [List.append_assoc] using eq)
    (by simp) (b++c++d) (by simp [hb,hc,hd]) (by simp [ha,he])
  have j := piece [a,b++c,d++e] (by simpa [List.append_assoc] using eq)
    (by simp) (d++e) (by simp [hd,he]) (by simp [ha,hb,hc])
  rw [←eq]
  simp only [List.count_append] at f g j ⊢
  omega
end VolumeII.Cuts
