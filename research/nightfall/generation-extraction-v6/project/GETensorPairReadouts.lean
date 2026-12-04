import GETensorAxisCode

/-! Surjectivity of every one- and two-coordinate original-site readout of
the recursive tensor-character code. This is the linear premise for the
zero-Wyner small-locality endpoint; no rank enumeration is used. -/
namespace Nightfall.GEv6.TensorAxis

def stitch (L : ℕ) (f g : BasisSites L → ZMod 2) : BasisSites (L+1) → ZMod 2 :=
  fun z => if z.1 = (0 : Fin 2) then f z.2 else g z.2

theorem evaluate_stitch (L : ℕ) (f g : BasisSites L → ZMod 2)
    (i : Fin 3) (x : Sites L) :
    evaluate (L+1) (stitch L f g) (i,x) = branch (evaluate L f x) (evaluate L g x) i := by
  change branch (evaluate L (fun y => stitch L f g (0,y)) x)
    (evaluate L (fun y => stitch L f g (1,y)) x) i = _
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [stitch,h]

private theorem branch_at_zero (x y : ZMod 2) : branch x y 0 = x := by simp [branch]
private theorem branch_at_one (x y : ZMod 2) : branch x y 1 = y := by
  have h : (1 : Fin 3) ≠ 0 := by decide
  simp [branch,h]
private theorem branch_at_two (x y : ZMod 2) : branch x y 2 = x+y := by
  have h0 : (2 : Fin 3) ≠ 0 := by decide
  have h1 : (2 : Fin 3) ≠ 1 := by decide
  simp [branch,h0,h1]

private theorem branch_single (i : Fin 3) (a : ZMod 2) :
    ∃ b c, branch b c i = a := by
  fin_cases i
  · exact ⟨a,0,branch_at_zero a 0⟩
  · exact ⟨0,a,branch_at_one 0 a⟩
  · exact ⟨a,0,(branch_at_two a 0).trans (add_zero a)⟩

private theorem branch_pair (i j : Fin 3) (h : i ≠ j) (a b : ZMod 2) :
    ∃ s t, branch s t i = a ∧ branch s t j = b := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact ⟨a,b,branch_at_zero a b,branch_at_one a b⟩
  · exact ⟨a,b-a,branch_at_zero a (b-a),
      (branch_at_two a (b-a)).trans (by ring)⟩
  · exact ⟨b,a,branch_at_one b a,branch_at_zero b a⟩
  · exact (h rfl).elim
  · exact ⟨b-a,a,branch_at_one (b-a) a,
      (branch_at_two (b-a) a).trans (by ring)⟩
  · exact ⟨b,a-b,(branch_at_two b (a-b)).trans (by ring),branch_at_zero b (a-b)⟩
  · exact ⟨a-b,b,(branch_at_two (a-b) b).trans (by ring),branch_at_one (a-b) b⟩
  · exact (h rfl).elim

theorem single_site_readout_surjective (L : ℕ) (x : Sites L) :
    Function.Surjective (fun q : BasisSites L → ZMod 2 => evaluate L q x) := by
  induction L with
  | zero => exact fun a => ⟨fun _ => a, rfl⟩
  | succ L ih =>
    change Fin 3 × Sites L at x
    obtain ⟨i,x⟩ := x
    intro a
    obtain ⟨b,c,hbc⟩ := branch_single i a
    obtain ⟨f,hf⟩ := ih x b
    obtain ⟨g,hg⟩ := ih x c
    refine ⟨stitch L f g, ?_⟩
    change evaluate (L+1) (stitch L f g) (i,x) = a
    rw [evaluate_stitch, show evaluate L f x = b from hf, show evaluate L g x = c from hg]
    exact hbc

theorem pair_site_readout_surjective (L : ℕ) (x y : Sites L) (h : x ≠ y) :
    Function.Surjective (fun q : BasisSites L → ZMod 2 => (evaluate L q x, evaluate L q y)) := by
  induction L with
  | zero =>
    change PUnit at x y
    exact (h (Subsingleton.elim x y : x = y)).elim
  | succ L ih =>
    change Fin 3 × Sites L at x y
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    rintro ⟨a,b⟩
    by_cases he : x = y
    · subst y
      have hij : i ≠ j := fun e => h (congrArg (fun k : Fin 3 => (k,x)) e)
      obtain ⟨s,t,hs,ht⟩ := branch_pair i j hij a b
      obtain ⟨f,hf⟩ := single_site_readout_surjective L x s
      obtain ⟨g,hg⟩ := single_site_readout_surjective L x t
      refine ⟨stitch L f g, Prod.ext ?_ ?_⟩
      · change evaluate (L+1) (stitch L f g) (i,x) = a
        rw [evaluate_stitch, show evaluate L f x = s from hf, show evaluate L g x = t from hg]
        exact hs
      · change evaluate (L+1) (stitch L f g) (j,x) = b
        rw [evaluate_stitch, show evaluate L f x = s from hf, show evaluate L g x = t from hg]
        exact ht
    · obtain ⟨s,t,hs⟩ := branch_single i a
      obtain ⟨s',t',ht⟩ := branch_single j b
      obtain ⟨f,hf⟩ := ih x y he (s,s')
      obtain ⟨g,hg⟩ := ih x y he (t,t')
      refine ⟨stitch L f g, Prod.ext ?_ ?_⟩
      · change evaluate (L+1) (stitch L f g) (i,x) = a
        rw [evaluate_stitch, show evaluate L f x = s from congrArg Prod.fst hf,
          show evaluate L g x = t from congrArg Prod.fst hg]
        exact hs
      · change evaluate (L+1) (stitch L f g) (j,y) = b
        rw [evaluate_stitch, show evaluate L f y = s' from congrArg Prod.snd hf,
          show evaluate L g y = t' from congrArg Prod.snd hg]
        exact ht

end Nightfall.GEv6.TensorAxis
