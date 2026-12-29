import VolumeII.Optimal
namespace VolumeII.Cuts
open Finset

/-- The adversary may take a fresh outage set for each consecutive piece.
The deleted phase may still have working contacts. -/
def Suppress (F : Finset L) (v : W) :=
  ∃ down : Finset L, down.card ≤ 4 ∧ ∀ i ∈ v, i ∈ F → i ∈ down

theorem suppress_iff (F : Finset L) (k : F.card = 5) (v : W) :
    Suppress F v ↔ ¬ ∀ i ∈ F, i ∈ v := by
  constructor
  · rintro ⟨D,d,h⟩ c
    have s : F ⊆ D := fun i hi => h i (c i hi) hi
    have := card_le_card s
    omega
  · intro h
    push Not at h
    obtain ⟨i,m,n⟩ := h
    refine ⟨F.erase i,by rw [card_erase_of_mem m,k],?_⟩
    exact fun j hj hF => mem_erase.mpr ⟨fun e => n (e ▸ hj),hF⟩

theorem erase_append (a : Fin 3) (v w : Plan) :
    omitPhase a (v++w) = omitPhase a v ++ omitPhase a w := by simp [omitPhase]

theorem erase_flat (a : Fin 3) (vs : List Plan) :
    (vs.map (omitPhase a)).flatten = omitPhase a vs.flatten := by
  induction vs <;> simp_all [omitPhase]

theorem lift_cut (a : Fin 3) (w : Plan) (u v : W) (h : omitPhase a w = u++v) :
    ∃ x y, w = x++y ∧ omitPhase a x = u ∧ omitPhase a y = v := by
  induction w generalizing u with
  | nil =>
    have e : u = [] ∧ v = [] := by simpa [omitPhase] using h.symm
    exact ⟨[],[],rfl,e.1.symm,e.2.symm⟩
  | cons q w ih =>
    have step (l : Plan) : omitPhase a (q::l) =
        if q.1 = a then omitPhase a l else q.2 :: omitPhase a l := by
      by_cases e : q.1 = a <;> simp [omitPhase,e]
    rw [step] at h
    split at h
    next e =>
      obtain ⟨x,y,rfl,b,c⟩ := ih _ h
      exact ⟨q::x,y,rfl,by rw [step,ite_eq_left e,b],c⟩
    next ne =>
      cases u with
      | nil => exact ⟨[],q::w,rfl,rfl,by rw [step,ite_eq_right ne];exact h⟩
      | cons i u =>
        obtain ⟨rfl,h'⟩ := List.cons.inj h
        obtain ⟨x,y,rfl,b,c⟩ := ih _ h'
        exact ⟨q::x,y,rfl,by rw [step,ite_eq_right ne,b],c⟩

theorem lift_partition (a : Fin 3) (w : Plan) (vs : List W) (h : vs.flatten = omitPhase a w)
    (ne : vs ≠ []) :
    ∃ xs : List Plan, xs.flatten = w ∧ xs.map (omitPhase a) = vs := by
  induction vs generalizing w with
  | nil => contradiction
  | cons u vs ih =>
    by_cases hv : vs = []
    · subst vs
      exact ⟨[w],by simp,by simp_all⟩
    obtain ⟨x,y,rfl,hx,hy⟩ := lift_cut a w u vs.flatten h.symm
    obtain ⟨xs,rfl,e⟩ := ih y hy.symm hv
    exact ⟨x::xs,rfl,by simp [hx,e]⟩

def Defeat (z : ℕ) (w : Plan) :=
  ∃ (a : Fin 3) (F : Finset L) (xs : List Plan), F.card = 5 ∧ xs.flatten = w ∧
  xs.length ≤ z+1 ∧ ∀ x ∈ xs, Suppress F (omitPhase a x)

theorem adversary (z : ℕ) (w : Plan) : robust z w ↔ ¬ Defeat z w := by
  constructor
  · rintro h ⟨a,F,xs,k,rfl,n,b⟩
    obtain ⟨v,m,all⟩ := h a _ (erase_flat a xs) (by simpa) F k
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact (suppress_iff _ k _).mp (b x mx) all
  · intro no a vs eq n F k
    by_contra! bad
    apply no
    by_cases hv : vs = []
    · subst vs
      refine ⟨a,F,[w],k,by simp,by simp,?_⟩
      intro v m
      simp at m
      subst v
      rw [←eq]
      exact ⟨∅,by simp,by simp⟩
    obtain ⟨xs,e,b⟩ := lift_partition _ _ _ eq hv
    refine ⟨a,F,xs,k,e,by simpa [←b] using n,?_⟩
    intro v mv
    apply (suppress_iff _ k _).mpr
    obtain ⟨i,h,m⟩ := bad (omitPhase a v) (by rw [←b];exact List.mem_map_of_mem mv)
    exact fun f => m (f i h)

theorem exact_motion (z : ℕ) (hz : z ≤ 5) :
    IsLeast {n | ∃ w : Plan, w.length = n ∧ ¬Defeat z w} (price z) := by
  obtain ⟨⟨w,r,e⟩,lower⟩ := theorem20_1 z hz
  refine ⟨⟨w,e,(adversary z w).mp r⟩,?_⟩
  rintro n ⟨v,rfl,h⟩
  exact lower v ((adversary _ _).mpr h)
end VolumeII.Cuts
