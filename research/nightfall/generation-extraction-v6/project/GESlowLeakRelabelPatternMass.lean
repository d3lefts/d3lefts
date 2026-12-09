import GESlowLeakUniformRelabel
import GESlowLeakFiniteKeyPattern

namespace Nightfall.GEv6.InjectionLaw
open Finset
noncomputable section
variable {T A : Type} [Fintype T] [Fintype A] [DecidableEq A]

def labelMatchMass (a z : T → A) : ℝ :=
  (∑ π : Equiv.Perm A, if ∀ i,π (z i)=a i then (1:ℝ) else 0)/
    (Fintype.card (Equiv.Perm A):ℝ)

/-- For each fixed assignment of actual pre-relabel labels, the entire
prescribed output pattern is impossible unless collisions match. If they
match, its probability is the reciprocal number of distinct-label lists. -/
theorem label_match_mass (a z : T → A) [Decidable (SameCollisionPattern a z)] :
    labelMatchMass a z =
      if SameCollisionPattern a z then
        ((Fintype.card A).descFactorial ((univ : Finset T).image a).card:ℝ)⁻¹
      else 0 := by
  classical
  by_cases h : SameCollisionPattern a z
  · rw [if_pos h]
    let e := keyPatternEquiv a ⟨z,h⟩
    let b : PatternClass a ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
    have hb (i : T) : b (classAt a i)=a i := rfl
    have he (i : T) : e (classAt a i)=z i := by
      have hh := (keyPatternEquiv (B:=A) a).left_inv ⟨z,h⟩
      exact congrArg (fun (w : {k : T → A // SameCollisionPattern a k}) => w.val i) hh
    have hiff (π : Equiv.Perm A) :
        (∀ i,π (z i)=a i) ↔ permuteEmbedding e π=b := by
      constructor
      · intro hπ
        apply DFunLike.ext
        intro c
        obtain ⟨i,_,hi⟩ := mem_image.mp c.property
        have hh : classAt a i=c := Subtype.ext hi
        rw [← hh]
        change π (e (classAt a i))=b (classAt a i)
        rw [he,hb,hπ]
      · intro hh i
        have hπ := congrArg (fun (w : PatternClass a ↪ A) => w (classAt a i)) hh
        change π (e (classAt a i))=b (classAt a i) at hπ
        simpa only [he,hb] using hπ
    calc
      _ = uniformPush (permuteEmbedding e) b := by
        unfold labelMatchMass uniformPush
        congr 1
        exact sum_congr rfl fun π _ => if_congr (hiff π) rfl rfl
      _ = _ := by simpa using uniform_relabel_embedding_mass e b
  · rw [if_neg h]
    unfold labelMatchMass
    have hn (π : Equiv.Perm A) : ¬∀ i,π (z i)=a i := by
      intro hπ
      apply h
      intro i j
      constructor
      · intro e
        rw [← hπ i,← hπ j,e]
      · intro e
        apply π.injective
        rw [hπ i,hπ j,e]
    simp [hn]

end
end Nightfall.GEv6.InjectionLaw
