import VolumeII.Contacts
namespace VolumeII.Network
open Plant Cuts Finset
abbrev Period := Cuts.Plan × Finset L
abbrev History := List Period

def allowed (z : ℕ) (w : Cuts.Plan) (h : History) :=
  (h.map Prod.fst).flatten = w ∧ h.length ≤ z+1 ∧ ∀ p ∈ h, p.2.card ≤ 4

def fire (d : Finset L) (p : Fin 3 × L) : T × (J → Bool) :=
  (p.1,fun j => decide (p.2 ∈ contacts j ∧ p.2 ∉ d))

def execute (h : History) : Schedule := h.flatMap fun p => p.1.map (fire p.2)

def Blind (u : Schedule) :=
  ∃ (j : J) (r : T), ∀ a ∈ u, a.2 j = true → a.1 = r

theorem outside (w : Cuts.Plan) (i : L) (r : Fin 3) :
    i ∈ omitPhase r w ↔ ∃ a ∈ w, a.1 ≠ r ∧ a.2 = i := by
  simp [omitPhase,and_assoc]

theorem obscured (z : ℕ) (w : Cuts.Plan) :
    Defeat z w ↔ ∃ h, allowed z w h ∧ Blind (execute h) := by
  classical
  constructor
  · rintro ⟨r,F,xs,k,e,n,hide⟩
    obtain ⟨j,jf⟩ := all_five F (mem_powersetCard.mpr ⟨subset_univ _,k⟩)
    choose d cap killed using fun x : {v // v ∈ xs} => hide x x.property
    let h := xs.attach.map fun x => (x.val,d x)
    refine ⟨h,⟨?_,?_,?_⟩,j,r,?_⟩
    · simpa [h,List.map_map,Function.comp_def] using e
    · simpa [h] using n
    · intro p m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact cap x
    · intro a ma hit
      obtain ⟨p,mp,b⟩ := List.mem_flatMap.mp ma
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mp
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp b
      simp only [fire,decide_eq_true_eq,jf] at hit
      by_contra ne
      exact hit.2 (killed x _ ((outside ..).mpr ⟨q,mq,ne,rfl⟩) hit.1)
  · rintro ⟨h,⟨e,n,c⟩,j,r,hidden⟩
    obtain ⟨F,f,k⟩ := exists_subset_card_eq (large j)
    refine ⟨r,F,h.map Prod.fst,k,e,by simpa,?_⟩
    intro x hx
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp hx
    refine ⟨p.2,c p mp,?_⟩
    intro i mi fi
    obtain ⟨a,ma,ne,rfl⟩ := (outside ..).mp mi
    by_contra alive
    have m : fire p.2 a ∈ execute h :=
      List.mem_flatMap.mpr ⟨p,mp,List.mem_map_of_mem ma⟩
    exact ne (hidden _ m (decide_eq_true ⟨f fi,alive⟩))

def separates (u : Schedule) := ∀ z w, Trial 0 z w u → z = w

theorem recovery (u : Schedule) : separates u ↔ ¬Blind u := by
  constructor
  · rintro good ⟨j,r,no⟩
    let a : State := ⟨0,fun _ => 0,fun _ => 0,fun _ => 0⟩
    let b : State := ⟨0,fun _ => 0,fun k => if k=j then -r else 0,
      fun k => if k=j then 1 else 0⟩
    have h : Trial 0 a b u := by
      rw [trajectory]
      refine ⟨⟨rfl,rfl⟩,?_⟩
      intro p mp k hit
      by_cases e : k = j
      · subst k
        simp [row,a,b,no p mp hit]
      · simp [row,a,b,e]
    have t := congrArg (fun z : State => z.y j) (good a b h)
    simp [a,b] at t
  · intro ok z w agree
    have live (j : J) (r : T) : ∃ a ∈ u, a.2 j = true ∧ a.1 ≠ r := by
      by_contra! h
      exact ok ⟨j,r,h⟩
    apply phase_suffices u 0 _ _ agree
    intro j
    obtain ⟨a,m,hit,_⟩ := live j 0
    obtain ⟨b,n,v,d⟩ := live j a.1
    exact ⟨a,m,b,n,hit,v,Ne.symm d⟩

theorem scheduler (z : ℕ) (w : Cuts.Plan) :
    robust z w ↔ ∀ h, allowed z w h → separates (execute h) := by
  rw [adversary,obscured]
  simp only [recovery,not_exists,not_and]

theorem end_to_end_motion (z : ℕ) (hz : z ≤ 5) :
    IsLeast {n | ∃ w : Cuts.Plan, w.length = n ∧
      ∀ h, allowed z w h → separates (execute h)} (price z) := by
  simp_rw [←scheduler,adversary]
  exact exact_motion z hz
end VolumeII.Network
