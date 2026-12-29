import VolumeII.Catalog

namespace VolumeII.Bench
open Questions Panel Finset

def Metrics (n N k d : ℕ) : Prop :=
  let s := service n
  let b := (columns n).toFinset
  s.card = N ∧ b.card = k ∧ observed s b ∧ (∀ f, observed s f → b ⊆ f) ∧
    IsLeast {h | Tree (bit (queries n).length) h s} d

theorem conclude {n w N k d : ℕ} {J M l : List ℕ} {p : Plan} {ps es : List (ℕ × ℕ)}
    (source : families n = (J,M))
    (setup : (queries n).length = w ∧ columns n = l ∧ es.map Prod.fst = l ∧
      l.toFinset.card = k ∧ ps.length = N)
    (depth : legal w p d = true ∧ leaves p = ps.length)
    (instances : witnesses ps J M) (separate : Bench.unique (presented ps) l)
    (pairs : necessary (presented ps) es) (ok : fits p J M)
    (lower : ∀ h, Tree (bit w) h (presented ps).toFinset → d ≤ h) :
    Metrics n N k d := by
  obtain ⟨width,cols,ids,card,size⟩ := setup
  obtain ⟨tree,total,eq,sep⟩ := census depth.1 ok instances separate depth.2
  unfold Metrics service
  rw [source,cols,width]
  refine ⟨total.trans size,card,sep,?_,tree,?_⟩
  · intro f h
    rw [eq] at h
    rw [←ids]
    exact force pairs h
  · intro h th
    exact lower h (eq ▸ (show Tree (bit w) h (complete J M) from th))

theorem adversary {xs others : List ℕ} {truth d w : ℕ}
    (hard : truth ∈ xs ∧ others ⊆ xs ∧ truth ∉ others ∧
      others.toFinset.card = d ∧ ∀ i : Fin w,
      (others.toFinset.filter fun x => bit w i x ≠ bit w i truth).card ≤ 1) :
    ∀ h, Tree (bit w) h xs.toFinset → d ≤ h := by
  intro h th
  obtain ⟨mem,sub,away,card,one⟩ := hard
  rw [←card]
  exact rivals th truth (List.mem_toFinset.mpr mem) others.toFinset
    (fun _ a => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp a)))
    (fun a => away (List.mem_toFinset.mp a)) one

theorem capacity {ps : List (ℕ × ℕ)} {l : List ℕ} {w : ℕ}
    (unique : Bench.unique (presented ps) l) (size : ps.length = 36) :
    ∀ h, Tree (bit w) h (presented ps).toFinset → 6 ≤ h := by
  intro h th
  have bound := leaf_bound (bit w) th
  rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ (List.IsChain.pairwise unique).nodup),
    presented,List.length_map,size] at bound
  by_contra! small
  have t : (2:ℕ)^h ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end VolumeII.Bench
