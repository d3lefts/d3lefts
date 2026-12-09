import Mathlib

namespace Nightfall.GEv6.InjectionLaw
open Finset
noncomputable section
variable {T A B : Type} [Fintype T] [DecidableEq A]

abbrev PatternClass (a : T → A) := ↥((univ : Finset T).image a)

def classAt (a : T → A) (i : T) : PatternClass a :=
  ⟨a i,mem_image_of_mem a (mem_univ i)⟩

private def representative (a : T → A) (c : PatternClass a) : T :=
  Classical.choose (mem_image.mp c.property)

private theorem representative_label (a : T → A) (c : PatternClass a) :
    a (representative a c)=c.val :=
  (Classical.choose_spec (mem_image.mp c.property)).2

def SameCollisionPattern (a : T → A) (k : T → B) : Prop :=
  ∀ i j, k i=k j ↔ a i=a j

/-- Exact correspondence between assignments of keys compatible with
the prescribed equality pattern and injections from its equality classes. -/
def keyPatternEquiv (a : T → A) :
    {k : T → B // SameCollisionPattern a k} ≃ (PatternClass a ↪ B) where
  toFun h :=
    ⟨fun c => h.val (representative a c),fun c d e => by
      apply Subtype.ext
      have he := (h.property (representative a c) (representative a d)).1 e
      simpa only [representative_label] using he⟩
  invFun f := ⟨fun i => f (classAt a i),fun i j => by
    constructor
    · intro h
      exact congrArg Subtype.val (f.injective h)
    · intro h
      exact congrArg f (Subtype.ext h)⟩
  left_inv k := by
    apply Subtype.ext
    funext i
    change k.val (representative a (classAt a i))=k.val i
    exact (k.property _ _).2 (representative_label a (classAt a i))
  right_inv e := by
    apply DFunLike.ext
    intro c
    change e (classAt a (representative a c))=e c
    exact congrArg e (Subtype.ext (representative_label a c))

theorem key_pattern_card (a : T → A) [Fintype B] [DecidableEq B]
    [Fintype {k : T → B // SameCollisionPattern a k}] :
    Fintype.card {k : T → B // SameCollisionPattern a k} =
      (Fintype.card B).descFactorial ((univ : Finset T).image a).card := by
  classical
  rw [Fintype.card_congr (keyPatternEquiv (B:=B) a),Fintype.card_embedding_eq]
  simp

end
end Nightfall.GEv6.InjectionLaw
