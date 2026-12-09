import DQ2BinarySection
import DQ2HeatBathScoreTransfer

namespace Nightfall.GEv6.HeatBath
open Finset Nightfall.DQ2
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def spin (b : Bool) : ℝ := if b then 1 else -1

/-- Canonical fibers of the original law; no coordinate is resampled
from a product reference. -/
abbrev Frozen (i : I) := {x : I → Bool // x i = false}

def freeze (i : I) (x : I → Bool) : Frozen i :=
  ⟨Function.update x i false, by simp⟩

def fill (i : I) (z : Frozen i) (b : Bool) : I → Bool :=
  Function.update z.val i b

@[simp] theorem fill_at (i : I) (z : Frozen i) (b : Bool) : fill i z b i = b := by
  simp [fill]

@[simp] theorem freeze_fill (i : I) (z : Frozen i) (b : Bool) :
    freeze i (fill i z b) = z := by
  apply Subtype.ext
  funext j
  by_cases h : j=i
  · subst j
    simpa [freeze] using z.property.symm
  · simp [freeze,fill,Function.update_of_ne h]

theorem fill_freeze (i : I) (x : I → Bool) : fill i (freeze i x) (x i) = x := by
  funext j
  by_cases h : j=i
  · subst j
    simp
  · simp [freeze,fill,Function.update_of_ne h]

def originalBinaryFibers (i : I) : (I → Bool) ≃ Frozen i × Bool where
  toFun x := (freeze i x,x i)
  invFun z := fill i z.1 z.2
  left_inv := fill_freeze i
  right_inv z := by rcases z with ⟨x,b⟩; simp

theorem sum_original_binary_fibers (i : I) (F : (I → Bool) → ℝ) :
    (∑ x,F x) = ∑ z : Frozen i, (F (fill i z false)+F (fill i z true)) := by
  calc
    _ = ∑ z : Frozen i × Bool,F (fill i z.1 z.2) :=
      Fintype.sum_equiv (originalBinaryFibers i) _ _ (fun x => (congrArg F (fill_freeze i x)).symm)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [add_comm]

def sectionWeight (ν : (I → Bool) → ℝ) (i : I) (z : Frozen i) : ℝ :=
  ν (fill i z false)+ν (fill i z true)

def conditionalSpin (ν : (I → Bool) → ℝ) (i : I) (z : Frozen i) : ℝ :=
  binaryConditionalMean (ν (fill i z false)) (ν (fill i z true))

def score (ν : (I → Bool) → ℝ) (i : I) (x : I → Bool) : ℝ :=
  spin (x i)-conditionalSpin ν i (freeze i x)

def condVarSpin (ν : (I → Bool) → ℝ) (i : I) (z : Frozen i) : ℝ :=
  1-(conditionalSpin ν i z)^2

/-- Original-law orthogonality against every complement-measurable
observable, including the other spins when the law is dependent. -/
theorem heatbath_score_orthogonal (ν : (I → Bool) → ℝ) (hν : ∀ x,0<ν x)
    (i : I) (g : Frozen i → ℝ) :
    (∑ x,ν x*g (freeze i x)*score ν i x)=0 := by
  rw [sum_original_binary_fibers i]
  apply sum_eq_zero
  intro z _
  simp only [score,freeze_fill,fill_at,spin,if_true,Bool.false_eq_true,if_false]
  have hh := binary_section_score_mean_zero
    (ν (fill i z false)) (ν (fill i z true))
    (ne_of_gt (add_pos (hν _) (hν _)))
  change ν (fill i z true)*(1-conditionalSpin ν i z)+
      ν (fill i z false)*(-1-conditionalSpin ν i z)=0 at hh
  calc
    _ = g z*(ν (fill i z true)*(1-conditionalSpin ν i z)+
        ν (fill i z false)*(-1-conditionalSpin ν i z)) := by ring
    _ = 0 := by rw [hh,mul_zero]

theorem heatbath_spin_score_cross (ν : (I → Bool) → ℝ) (hν : ∀ x,0<ν x)
    (i : I) :
    (∑ x,ν x*spin (x i)*score ν i x) =
      ∑ z : Frozen i,sectionWeight ν i z*condVarSpin ν i z := by
  rw [sum_original_binary_fibers i]
  apply sum_congr rfl
  intro z _
  simp only [score,freeze_fill,fill_at,spin,if_true,Bool.false_eq_true,if_false]
  have hh := binary_section_spin_score
    (ν (fill i z false)) (ν (fill i z true))
    (ne_of_gt (add_pos (hν _) (hν _)))
  change ν (fill i z true)*(1-conditionalSpin ν i z)+
        ν (fill i z false)*(1+conditionalSpin ν i z) = _ at hh
  change _ = (ν (fill i z false)+ν (fill i z true)) *
      (1-binaryConditionalMean (ν (fill i z false)) (ν (fill i z true))^2)
  rw [← hh]
  ring

/-- The native heat-bath influence is computed on original-law pairs. -/
def nativeInfluence (ν : (I → Bool) → ℝ) (i : I) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ z : Frozen i, (ν (fill i z false)*ν (fill i z true)/sectionWeight ν i z) *
    (f (fill i z true)-f (fill i z false))^2

/-- Exact influence/gradient law for an observable affine in the
selected binary coordinate on each section. -/
theorem heatbath_native_influence_of_gradient
    (ν : (I → Bool) → ℝ) (hν : ∀ x,0<ν x) (i : I)
    (f : (I → Bool) → ℝ) (g : Frozen i → ℝ)
    (hg : ∀ z,f (fill i z true)-f (fill i z false)=2*g z) :
    nativeInfluence ν i f = ∑ z : Frozen i,sectionWeight ν i z*condVarSpin ν i z*(g z)^2 := by
  unfold nativeInfluence
  apply sum_congr rfl
  intro z _
  have hpos : 0 < sectionWeight ν i z := add_pos (hν _) (hν _)
  have hv := binary_section_variance_eq (ν (fill i z false)) (ν (fill i z true)) hpos.ne'
  change condVarSpin ν i z = 4*ν (fill i z false)*ν (fill i z true)/(sectionWeight ν i z)^2 at hv
  rw [hg z,hv]
  field_simp [hpos.ne']
  <;> ring

end
end Nightfall.GEv6.HeatBath
