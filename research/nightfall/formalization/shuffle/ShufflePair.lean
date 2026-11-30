import ShuffleLower
import ShuffleGeometry

set_option autoImplicit false
namespace Nightfall.Shuffle

theorem rawCheck_order_sound {n k : Nat} {c : RawCertificate} {rel : Nat → Nat → Bool}
    {x : Word n} (hr : BoolRelSound rel x) (h : rawCheck n k c rel = true) :
    ShuffleOfOrder k c.order x := by
  unfold rawCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ht,p,hp⟩ := geometryCheck_sound h.1
  have direction : ∀ i j : Fin c.order, i.val < j.val →
      (∀ a, x (p.block a i) < x (p.block a j)) ∨
      (∀ a, x (p.block a j) < x (p.block a i)) := by
    intro i j hij
    have h₀ := allN_at (allN_at h.2 i.isLt) j.isLt
    rw [if_pos hij] at h₀
    simp only [Bool.or_eq_true] at h₀
    rcases h₀ with h₁ | h₁
    · left
      intro a
      apply hr
      rw [hp a i,hp a j]
      exact allN_at h₁ a.isLt
    · right
      intro a
      apply hr
      rw [hp a j,hp a i]
      exact allN_at h₁ a.isLt
  refine ⟨p,?_⟩
  intro a b i j
  by_cases hij : i.val < j.val
  · rcases direction i j hij with hh | hh
    · exact ⟨fun _ => hh b,fun _ => hh a⟩
    · have ha : ¬ x (p.block a i) < x (p.block a j) := by have h := hh a; omega
      have hb : ¬ x (p.block b i) < x (p.block b j) := by have h := hh b; omega
      simp [ha,hb]
  · by_cases hji : j.val < i.val
    · rcases direction j i hji with hh | hh
      · have ha : ¬ x (p.block a i) < x (p.block a j) := by have h := hh a; omega
        have hb : ¬ x (p.block b i) < x (p.block b j) := by have h := hh b; omega
        simp [ha,hb]
      · exact ⟨fun _ => hh b,fun _ => hh a⟩
    · have he : i=j := Fin.ext (by omega)
      subst j
      simp


def PairForces (k n : Nat) : Prop :=
  ∀ x : Word n, InjectiveWord x → ShuffleOfOrder k 2 x

def ExactPairThreshold (k n : Nat) : Prop :=
  PairForces k n ∧ ∀ m, m<n → ¬ PairForces k m

theorem pair_forces_monotone {k n m : Nat} (h : n≤m) (force : PairForces k n) :
    PairForces k m := by
  intro x hx
  let y : Word n := fun i => x (prefixEmbedding h i)
  have hy : InjectiveWord y := by
    intro i j he
    have hv := congrArg (fun z : Fin m => z.val) (hx _ _ he)
    exact Fin.ext hv
  obtain ⟨p,hp⟩ := force y hy
  obtain ⟨q,hq⟩ := lift_partition h p
  refine ⟨q,?_⟩
  intro a b i j
  rw [hq a i,hq a j,hq b i,hq b j]
  exact hp a b i j

theorem pair_exact_from_adjacent {k n : Nat} (hn : 0<n)
    (upper : PairForces k n) (lower : ¬ PairForces k (n-1)) :
    ExactPairThreshold k n := by
  refine ⟨upper,?_⟩
  intro m hm hf
  exact lower (pair_forces_monotone (by omega : m≤n-1) hf)

theorem pair_forces_unrestricted {k n : Nat} (h : PairForces k n) : Forces k n :=
  fun x hx => ⟨2,by decide,h x hx⟩

theorem pair_clause_sound {n k : Nat} {x : Word n}
    (hx : InjectiveWord x) (avoid : ¬ ShuffleOfOrder k 2 x) (c : Clause)
    (cert : RawCertificate) (ht : cert.order=2)
    (h : rawCheck n k cert (clauseRel c) = true) :
    ClauseSat (wordVal x) c := by
  classical
  by_cases hs : ClauseSat (wordVal x) c
  · exact hs
  · have hp := rawCheck_order_sound (clauseRel_sound hx (not_sat_allFalse hs)) h
    rw [ht] at hp
    exact False.elim (avoid hp)

theorem noPair_of_windows {n k : Nat} {x : Word n}
    (hk : 0<k) (labels : Nat → Nat) (cmp : Nat → Nat → Bool)
    (agree : LabelsAgree x labels cmp)
    (checks : ∀ s, s+k*2≤n → ∃ tree, windowCheck n k 2 s labels cmp tree=true) :
    ¬ ShuffleOfOrder k 2 x := by
  rintro ⟨p,hp⟩
  obtain ⟨tree,hc⟩ := checks p.start p.fits
  exact window_dual_sound hk p labels cmp tree agree hc hp

#print axioms rawCheck_order_sound
#print axioms pair_forces_monotone
#print axioms pair_exact_from_adjacent
#print axioms pair_forces_unrestricted
#print axioms pair_clause_sound
#print axioms noPair_of_windows

end Nightfall.Shuffle
