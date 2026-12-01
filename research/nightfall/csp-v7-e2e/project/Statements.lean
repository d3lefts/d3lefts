import Mathlib

namespace Nightfall.CSP.V7

-- The exact trigonometric polynomial determined by the three lag coefficients.
def visibility (a b c x y : ℝ) : ℝ :=
  a^2+b^2+c^2+2*(a*b+b*c)*x+2*a*c*y

def Homometry : Prop :=
  (∀ x y : ℝ, visibility (3/50) (19/50) (28/50) x y =
               visibility (12/50) (31/50) (7/50) x y) ∧
  (19/50 : ℝ)+2*(28/50) = 3/2 ∧
  (31/50 : ℝ)+2*(7/50) = 9/10 ∧
  (19/50 : ℝ) ≠ 31/50

def evenArea (b q c r : ℝ) : ℝ := b+q*r^2+c*r^4
def qNumerator (a b c : ℝ) : ℝ := -13*a/24+2*b/3-c/8
def cNumerator (a b c : ℝ) : ℝ := a/24-b/15+c/40

def OffsetCancellation : Prop :=
  ∀ b q c r : ℝ,
  qNumerator (evenArea b q c r) (evenArea b q c (2*r)) (evenArea b q c (3*r)) = q*r^2 ∧
  cNumerator (evenArea b q c r) (evenArea b q c (2*r)) (evenArea b q c (3*r)) = c*r^4

def OffsetNoise : Prop :=
  ∀ a b c e : ℝ, 0 ≤ e → |a| ≤ e → |b| ≤ e → |c| ≤ e →
    |qNumerator a b c| ≤ 4*e/3 ∧ |cNumerator a b c| ≤ 2*e/15

def nullArea (q r : ℝ) : ℝ := r^2-q*r^4/6

def NullCancellation : Prop :=
  ∀ q r : ℝ, nullArea q (2*r)-4*nullArea q r = -2*q*r^4

def NullNoise : Prop :=
  ∀ r C e1 e2 d1 d2 : ℝ, 0 < r → 0 ≤ C → 0 ≤ e1 → 0 ≤ e2 →
    |d1| ≤ C*r^5+e1 → |d2| ≤ C*(2*r)^5+e2 →
      |(d2-4*d1)/(2*r^4)| ≤ 18*C*r+(e2+4*e1)/(2*r^4)

-- Scalar contractions: E = E(n,n), S = S(n,n), D = S0i ni.
def CornerAngular : Prop :=
  ∀ E S D S00 R : ℝ,
    (2/3)*(E+S00/2-S/2-R/12)-(1/6)*(S00+2*D+S) =
      -R/18-D/3+2*E/3-(S-S00/3)/2

-- The fixed-volume coefficient follows after subtracting the angular mean
-- and replacing it with the fixed-volume Einstein contraction.
def FixedVolumeAngular : Prop :=
  ∀ L mean G : ℝ, L-mean-G/15 = -G/15+(L-mean)

def spectralDenom (l : ℕ) : ℝ := (l:ℝ)^2+l+1

def GibbsRatios : Prop :=
  ∀ c0 : ℝ, 0 < c0 →
    (c0/spectralDenom 1)/c0 = 1/3 ∧ (c0/spectralDenom 2)/c0 = 1/7

-- Sharp scalar optimization of the stated resolution majorant.
def ResolutionMinimum : Prop :=
  ∀ C B s t : ℝ, 0 < C → 0 < s → 0 < t → B = C*t^4 →
    3*C*t+B/t^3 ≤ 3*C*s+B/s^3

end Nightfall.CSP.V7
