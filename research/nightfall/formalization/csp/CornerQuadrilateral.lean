import Mathlib

/-!
# Corner–quadrilateral compatibility, exact inversion and sharp distortion

Component research formalization, not a certification of the CSP manuscript.
The geometric inputs are explicitly the Gauss contraction and the previously
derived corner coefficient; no quantum compatibility principle is assumed proved.
All quantities in the reconstruction are real frame components.
-/

namespace Nightfall.CSP.CornerQuadrilateral

def corner (E rt rn mixed : ℝ) : ℝ :=
  (2 / 3) * E - (1 / 6) * (rt + rn + 2 * mixed)

def spatialDefect (R rt rn E b : ℝ) : ℝ :=
  (4 / 3) * (R / 2 + rt - rn - E - b)

/-- The Gauss-corrected even residual is independent of the electric curvature
    component E and of the extrinsic determinant b. -/
theorem even_cancellation (R rt rn E b mixed : ℝ) :
    spatialDefect R rt rn E b + corner E rt rn mixed +
      corner E rt rn (-mixed) + (4 / 3) * b =
    (rt + R / 4) - (5 / 3) * (rn - R / 4) := by
  unfold spatialDefect corner
  ring

theorem odd_cancellation (E rt rn mixed : ℝ) :
    corner E rt rn mixed - corner E rt rn (-mixed) =
      -(2 / 3) * mixed := by
  unfold corner
  ring

/-- Scalar recovery from three mutually perpendicular even corner coefficients.
    The hypotheses are the signed Ricci contractions in an orthonormal frame. -/
theorem scalar_recovery (R rt rx ry rz ex ey ez : ℝ)
    (he : ex + ey + ez = rt) (hr : rx + ry + rz = R + rt) :
    R = -6 * (corner ex rt rx 0 + corner ey rt ry 0 +
      corner ez rt rz 0) := by
  unfold corner
  linarith

@[ext] structure Frame where
  tt : ℝ
  xx : ℝ
  yy : ℝ
  zz : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ
  tx : ℝ
  ty : ℝ
  tz : ℝ

def TraceFree (s : Frame) : Prop :=
  s.tt = s.xx + s.yy + s.zz

@[ext] structure Residuals where
  cx : ℝ
  cy : ℝ
  cz : ℝ
  cxy : ℝ
  cxz : ℝ
  cyz : ℝ
  ox : ℝ
  oy : ℝ
  oz : ℝ

/-- Axes and rational directions (3e_i+4e_j)/5; odd residuals on axes. -/
def encode (s : Frame) : Residuals where
  cx := s.tt - (5/3) * s.xx
  cy := s.tt - (5/3) * s.yy
  cz := s.tt - (5/3) * s.zz
  cxy := s.tt - (5/3) * ((9/25)*s.xx + (16/25)*s.yy + (24/25)*s.xy)
  cxz := s.tt - (5/3) * ((9/25)*s.xx + (16/25)*s.zz + (24/25)*s.xz)
  cyz := s.tt - (5/3) * ((9/25)*s.yy + (16/25)*s.zz + (24/25)*s.yz)
  ox := -(2/3) * s.tx
  oy := -(2/3) * s.ty
  oz := -(2/3) * s.tz

def decode (r : Residuals) : Frame where
  tt := (3/4) * (r.cx + r.cy + r.cz)
  xx := -(3/20)*r.cx + (9/20)*r.cy + (9/20)*r.cz
  yy := (9/20)*r.cx - (3/20)*r.cy + (9/20)*r.cz
  zz := (9/20)*r.cx + (9/20)*r.cy - (3/20)*r.cz
  xy := (5/8) * ((9/25)*r.cx + (16/25)*r.cy - r.cxy)
  xz := (5/8) * ((9/25)*r.cx + (16/25)*r.cz - r.cxz)
  yz := (5/8) * ((9/25)*r.cy + (16/25)*r.cz - r.cyz)
  tx := -(3/2) * r.ox
  ty := -(3/2) * r.oy
  tz := -(3/2) * r.oz

theorem decode_tracefree (r : Residuals) : TraceFree (decode r) := by
  unfold TraceFree
  dsimp [decode]
  ring

theorem decode_encode (s : Frame) (h : TraceFree s) :
    decode (encode s) = s := by
  unfold TraceFree at h
  ext <;> dsimp [decode, encode] <;> linarith [h]

theorem encode_decode (r : Residuals) : encode (decode r) = r := by
  ext <;> dsimp [decode, encode] <;> ring

def zeroFrame : Frame := ⟨0,0,0,0,0,0,0,0,0,0⟩
def zeroResiduals : Residuals := ⟨0,0,0,0,0,0,0,0,0⟩

theorem zero_decode : decode zeroResiduals = zeroFrame := by
  ext <;> norm_num [decode, zeroResiduals, zeroFrame]

theorem zero_encode : encode zeroFrame = zeroResiduals := by
  ext <;> norm_num [encode, zeroFrame, zeroResiduals]

/-- Exactly nine independent residuals characterize trace-free Ricci vanishing. -/
theorem nine_zero_iff (s : Frame) (h : TraceFree s) :
    encode s = zeroResiduals ↔ s = zeroFrame := by
  constructor
  · intro hz
    calc
      s = decode (encode s) := (decode_encode s h).symm
      _ = decode zeroResiduals := congrArg decode hz
      _ = zeroFrame := zero_decode
  · intro hz
    rw [hz, zero_encode]

def ResidualBound (r : Residuals) (eps : ℝ) : Prop :=
  |r.cx| ≤ eps ∧ |r.cy| ≤ eps ∧ |r.cz| ≤ eps ∧
  |r.cxy| ≤ eps ∧ |r.cxz| ≤ eps ∧ |r.cyz| ≤ eps ∧
  |r.ox| ≤ eps ∧ |r.oy| ≤ eps ∧ |r.oz| ≤ eps

/-- Componentwise inverse norm bounds; in particular the infinity-to-infinity
    operator norm is at most 9/4. -/
theorem component_stability (r : Residuals) (eps : ℝ)
    (h : ResidualBound r eps) :
    |(decode r).tt| ≤ (9/4)*eps ∧
    |(decode r).xx| ≤ (21/20)*eps ∧
    |(decode r).yy| ≤ (21/20)*eps ∧
    |(decode r).zz| ≤ (21/20)*eps ∧
    |(decode r).xy| ≤ (5/4)*eps ∧
    |(decode r).xz| ≤ (5/4)*eps ∧
    |(decode r).yz| ≤ (5/4)*eps ∧
    |(decode r).tx| ≤ (3/2)*eps ∧
    |(decode r).ty| ≤ (3/2)*eps ∧
    |(decode r).tz| ≤ (3/2)*eps := by
  rcases h with ⟨hx,hy,hz,hxy,hxz,hyz,hox,hoy,hoz⟩
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  obtain ⟨hy1,hy2⟩ := abs_le.mp hy
  obtain ⟨hz1,hz2⟩ := abs_le.mp hz
  obtain ⟨hxy1,hxy2⟩ := abs_le.mp hxy
  obtain ⟨hxz1,hxz2⟩ := abs_le.mp hxz
  obtain ⟨hyz1,hyz2⟩ := abs_le.mp hyz
  obtain ⟨hox1,hox2⟩ := abs_le.mp hox
  obtain ⟨hoy1,hoy2⟩ := abs_le.mp hoy
  obtain ⟨hoz1,hoz2⟩ := abs_le.mp hoz
  dsimp [decode]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply abs_le.mpr
  all_goals constructor <;> linarith

/-- A unit residual vector attains the 9/4 bound. -/
theorem sharp_time_stability :
    ∃ r : Residuals, ResidualBound r 1 ∧ (decode r).tt = 9/4 := by
  refine ⟨⟨1,1,1,0,0,0,0,0,0⟩, ?_, ?_⟩
  · norm_num [ResidualBound]
  · norm_num [decode]

/-! Equal-side, equal-diagonal four-point obstruction.
    The Euclidean square has diagonal k times its side (k = sqrt 2).
    The target has diagonals d and sides s, with d >= k*s.
    An error e for any quadrilateral metric forces the inequality below
    when e <= d. No assumption of an optimal embedding is made. -/

def optimalError (d s k : ℝ) : ℝ := (d - k*s) / (1+k)

theorem quadrilateral_error_lower (d s k e : ℝ)
    (hk : 0 < k) (hk2 : k^2 = 2) (hs : 0 ≤ s) (he : 0 ≤ e)
    (hquad : 2*(d-e)^2 ≤ 4*(s+e)^2) :
    optimalError d s k ≤ e := by
  have hp : 0 < 1+k := by linarith
  have hks : 0 ≤ k*(s+e) := mul_nonneg (le_of_lt hk) (by linarith)
  have hsq : (k*(s+e))^2 = 2*(s+e)^2 := by
    calc
      (k*(s+e))^2 = k^2*(s+e)^2 := by ring
      _ = 2*(s+e)^2 := by rw [hk2]
  have hlinear : d-e ≤ k*(s+e) := by
    by_contra hn
    have hgt : k*(s+e) < d-e := lt_of_not_ge hn
    have hprod : 0 < (d-e-k*(s+e))*(d-e+k*(s+e)) :=
      mul_pos (by linarith) (by linarith)
    have hdif : 0 < (d-e)^2 - (k*(s+e))^2 := by
      calc
        0 < (d-e-k*(s+e))*(d-e+k*(s+e)) := hprod
        _ = (d-e)^2 - (k*(s+e))^2 := by ring
    linarith [hquad, hsq, hdif]
  unfold optimalError
  apply (div_le_iff₀ hp).2
  nlinarith [hlinear]

/-- The Euclidean square attains the lower bound, with side s+e and diagonal
    k*(s+e). The last equality is its exact quadrilateral equality. -/
theorem sharp_square (d s k : ℝ)
    (hk : 0 < k) (hk2 : k^2 = 2) (hs : 0 ≤ s) (hd : k*s ≤ d) :
    0 ≤ optimalError d s k ∧
    0 ≤ s + optimalError d s k ∧
    d - k*(s + optimalError d s k) = optimalError d s k ∧
    2*(k*(s + optimalError d s k))^2 = 4*(s + optimalError d s k)^2 := by
  have hp : 0 < 1+k := by linarith
  have he : 0 ≤ optimalError d s k :=
    div_nonneg (sub_nonneg.mpr hd) (le_of_lt hp)
  have hm : optimalError d s k * (1+k) = d-k*s := by
    unfold optimalError
    exact div_mul_cancel₀ _ (ne_of_gt hp)
  refine ⟨he, by linarith, ?_, ?_⟩
  · nlinarith [hm]
  · calc
      2*(k*(s + optimalError d s k))^2 =
          2*k^2*(s + optimalError d s k)^2 := by ring
      _ = 4*(s + optimalError d s k)^2 := by rw [hk2]; ring

end Nightfall.CSP.CornerQuadrilateral
