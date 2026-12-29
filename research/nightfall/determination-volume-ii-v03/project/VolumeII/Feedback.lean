import VolumeII.Base
import VolumeII.Obstruction
/-! A terminal steering relation is a predicate of the chosen word and
the trace seen by the scheduler. Any actual deterministic stopping tree
gives such a relation. Existence and separation suffice for the lower bound.
The decoder knows the environment h. -/
namespace VolumeII.Feedback
variable {X Y H W : Type} [AddCommGroup X] [AddCommGroup Y]
def Adaptive (obs : H → W → X →+ Y) (budget : W → Prop) :=
  ∃ stop : W → Y → Prop,
    (∀ h x, ∃ w, budget w ∧ stop w (obs h w x)) ∧
    ∀ h w x y, stop w (obs h w x) → obs h w x = obs h w y → x = y

theorem corollary18_3 [Nonempty H] (obs : H → W → X →+ Y) (budget : W → Prop) :
    Adaptive obs budget ↔ ∃ w, budget w ∧ ∀ h, Function.Injective (obs h w) := by
  constructor
  · rintro ⟨stop,run,exactness⟩
    obtain ⟨h₀⟩ := ‹Nonempty H›
    obtain ⟨w,c,s⟩ := run h₀ 0
    rw [map_zero] at s
    refine ⟨w,c,fun h x y e => ?_⟩
    have q := exactness h w 0 (x-y) (by rwa [map_zero]) (by rw [map_zero,map_sub,e,sub_self])
    exact sub_eq_zero.mp q.symm
  · rintro ⟨w,k,f⟩
    refine ⟨fun v _ => v = w,fun h x => ⟨w,k,rfl⟩,?_⟩
    rintro h u x y rfl e
    exact f h e

/-- Eliminating the first rotation is a triangular substitution.
The leading records determine the base uniquely once innovations are fixed. -/
theorem triangular {A B C D : Type} [Nonempty C]
    (first : A → B ≃ C) (rest : A → D) :
    Function.Injective (fun p : A × B => (first p.1 p.2,rest p.1)) ↔
      Function.Injective rest := by
  constructor
  · intro h x y same
    obtain ⟨c⟩ := ‹Nonempty C›
    have eq : (x,(first x).symm c) = (y,(first y).symm c) :=
      h (by simp [same])
    exact congrArg Prod.fst eq
  · intro h x y e
    obtain ⟨a,b⟩ := Prod.ext_iff.mp e
    have g := h b
    exact Prod.ext g ((first y.1).injective (by simpa only [g] using a))

theorem counted {A B C D : Type} [Fintype C] [Fintype D]
    (first : A → B ≃ C) (rest : A → D)
    [Fintype ↥(Set.range rest)]
    [Fintype ↥(Set.range (fun p : A × B => (first p.1 p.2,rest p.1)))] :
    Fintype.card ↥(Set.range (fun p : A × B => (first p.1 p.2,rest p.1))) =
    Fintype.card C * Fintype.card ↥(Set.range rest) := by
  let f : C × ↥(Set.range rest) → ↥(Set.range (fun p : A × B => (first p.1 p.2,rest p.1))) :=
    fun p => ⟨(p.1,p.2.val),by
      obtain ⟨x,hx⟩ := p.2.property
      exact ⟨(x,(first x).symm p.1),by simp [hx]⟩⟩
  have inj : Function.Injective f := by
    intro p q e
    have a := congrArg Subtype.val e
    exact Prod.ext (Prod.ext_iff.mp a).1 (Subtype.ext (Prod.ext_iff.mp a).2)
  have onto : Function.Surjective f := by
    rintro ⟨_,⟨⟨a,b⟩,rfl⟩⟩
    exact ⟨(first a b,Set.rangeFactorization rest a),rfl⟩
  rw [←Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩),Fintype.card_prod]

theorem visits {n : ℕ} (a b : ℕ → X) (h : 0 < n) :
    (∀ q, a q = b q) ↔ (∀ q < n, a q = b q) ∧
      ∀ q, n ≤ q → a q - a (q-n) = b q - b (q-n) := by
  constructor
  · exact fun e => ⟨fun q _ => e q,fun q _ => by rw [e q,e (q-n)]⟩
  · rintro ⟨f,r⟩ q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      by_cases l : q < n
      · exact f q l
      · have e := r q (by omega)
        rw [ih (q-n) (by omega)] at e
        exact sub_left_inj.mp e
end VolumeII.Feedback
