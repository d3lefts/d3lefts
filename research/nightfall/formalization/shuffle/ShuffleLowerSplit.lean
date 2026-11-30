import ShuffleLower

set_option autoImplicit false
namespace Nightfall.Shuffle

theorem lower_allN_intro {n : Nat} {f : Nat → Bool}
    (h : ∀ i, i<n → f i=true) : allN n f=true := by
  unfold allN
  apply List.all_eq_true.mpr
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem lower_profile_step (labels : Nat → Nat) (stop : Nat)
    (test : List Nat → Bool) (t start : Nat) (rev : List Nat)
    (h : ∀ d, d<stop-start → firstInRun labels start (start+d)=true →
      checkProfiles labels stop test t (start+d+1) (labels (start+d)::rev)=true) :
    checkProfiles labels stop test (t+1) start rev=true := by
  change allN (stop-start) (fun d =>
    if firstInRun labels start (start+d) then
      checkProfiles labels stop test t (start+d+1) (labels (start+d)::rev)
    else true)=true
  apply lower_allN_intro
  intro d hd
  by_cases hc : firstInRun labels start (start+d)=true
  · simp only [hc, if_true]
    exact h d hd hc
  · have hc' : firstInRun labels start (start+d)=false := by
      cases he : firstInRun labels start (start+d) <;> simp_all
    simp [hc']

theorem lower_window_assemble {n k t s : Nat} {labels : Nat → Nat}
    {cmp : Nat → Nat → Bool} {tree : DualTree}
    (h₁ : allDual (fun w => decide (0 < windowTotal n k t s labels w)) tree=true)
    (h₂ : checkProfiles labels (s+k*t) (profileTest k t cmp tree) t s []=true) :
    windowCheck n k t s labels cmp tree=true := by
  simp only [windowCheck,Bool.and_eq_true]
  exact ⟨h₁,h₂⟩

#print axioms lower_profile_step
#print axioms lower_window_assemble
end Nightfall.Shuffle
