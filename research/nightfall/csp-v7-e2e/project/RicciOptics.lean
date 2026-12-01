import CurvatureDeterminant

namespace Nightfall.CSP.V7

/-! Exact finite directional Ricci inverse (8.3). Components are the
trace-free symmetric Ricci tensor in signature (-,+,+,+). -/
structure RicciNine where
  spatial : Fin 3 → ℝ
  mixed : Fin 3 → ℝ
  cross : Fin 3 → ℝ -- ordered 12,13,23

def ricci00 (S : RicciNine) : ℝ := ∑ i, S.spatial i

def pairAxes : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]

structure RicciReadings where
  plus : Fin 3 → ℝ
  minus : Fin 3 → ℝ
  diagonal : Fin 3 → ℝ

noncomputable def ricciRead (S : RicciNine) : RicciReadings :=
  ⟨fun i => ricci00 S+2*S.mixed i+S.spatial i,
    fun i => ricci00 S-2*S.mixed i+S.spatial i,
    fun i => let a := (pairAxes i).1
             let b := (pairAxes i).2
             ricci00 S+(S.spatial a+S.spatial b)/2+S.cross i+
               Real.sqrt 2*(S.mixed a+S.mixed b)⟩

def axialSum (Q : RicciReadings) (i : Fin 3) : ℝ :=
  (Q.plus i+Q.minus i)/2
def axialDiff (Q : RicciReadings) (i : Fin 3) : ℝ :=
  (Q.plus i-Q.minus i)/4
def reconstruct00 (Q : RicciReadings) : ℝ := (∑ i, axialSum Q i)/4

noncomputable def ricciInverse (Q : RicciReadings) : RicciNine :=
  ⟨fun i => axialSum Q i-reconstruct00 Q,
   axialDiff Q,
   fun i => let a := (pairAxes i).1
            let b := (pairAxes i).2
            Q.diagonal i-(axialSum Q a+axialSum Q b)/2-
              Real.sqrt 2*(axialDiff Q a+axialDiff Q b)⟩

theorem axialSum_exact (S : RicciNine) (i : Fin 3) :
    axialSum (ricciRead S) i = ricci00 S+S.spatial i := by
  unfold axialSum ricciRead
  ring

theorem axialDiff_exact (S : RicciNine) (i : Fin 3) :
    axialDiff (ricciRead S) i = S.mixed i := by
  unfold axialDiff ricciRead
  ring

theorem reconstruct00_exact (S : RicciNine) :
    reconstruct00 (ricciRead S) = ricci00 S := by
  unfold reconstruct00
  simp_rw [axialSum_exact]
  rw [Finset.sum_add_distrib]
  simp [ricci00]
  ring

theorem ricci_inverse (S : RicciNine) : ricciInverse (ricciRead S) = S := by
  cases S with
  | mk a b c =>
    congr 1
    · funext i
      change axialSum (ricciRead ⟨a,b,c⟩) i-reconstruct00 (ricciRead ⟨a,b,c⟩) = a i
      rw [axialSum_exact,reconstruct00_exact]
      ring
    · funext i
      exact axialDiff_exact ⟨a,b,c⟩ i
    · funext i
      change (ricciRead ⟨a,b,c⟩).diagonal i-
        (axialSum (ricciRead ⟨a,b,c⟩) (pairAxes i).1+
          axialSum (ricciRead ⟨a,b,c⟩) (pairAxes i).2)/2-
        Real.sqrt 2*(axialDiff (ricciRead ⟨a,b,c⟩) (pairAxes i).1+
          axialDiff (ricciRead ⟨a,b,c⟩) (pairAxes i).2) = c i
      rw [axialSum_exact,axialSum_exact,axialDiff_exact,axialDiff_exact]
      simp only [ricciRead]
      ring

theorem ricci_read_injective : Function.Injective ricciRead := by
  intro S T h
  have h' := congrArg ricciInverse h
  simpa only [ricci_inverse] using h'

-- Exact sharp row errors; E denotes the common componentwise raw error.
theorem axial00_error (p0 m0 p1 m1 p2 m2 E : ℝ)
    (h0 : |p0| ≤ E) (h1 : |m0| ≤ E) (h2 : |p1| ≤ E)
    (h3 : |m1| ≤ E) (h4 : |p2| ≤ E) (h5 : |m2| ≤ E) :
    |(p0+m0+p1+m1+p2+m2)/8| ≤ 3*E/4 := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,
    (abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,
    (abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4).1,(abs_le.mp h4).2,
    (abs_le.mp h5).1,(abs_le.mp h5).2]

theorem axial0i_error (p m E : ℝ) (hp : |p| ≤ E) (hm : |m| ≤ E) :
    |(p-m)/4| ≤ E/2 := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2,
    (abs_le.mp hm).1,(abs_le.mp hm).2]

theorem axialii_error (p0 m0 p1 m1 p2 m2 E : ℝ)
    (h0 : |p0| ≤ E) (h1 : |m0| ≤ E) (h2 : |p1| ≤ E)
    (h3 : |m1| ≤ E) (h4 : |p2| ≤ E) (h5 : |m2| ≤ E) :
    |(3*p0+3*m0-p1-m1-p2-m2)/8| ≤ 5*E/4 := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,
    (abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,
    (abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4).1,(abs_le.mp h4).2,
    (abs_le.mp h5).1,(abs_le.mp h5).2]

theorem cross_error (d p m p' m' E : ℝ)
    (hd : |d| ≤ E) (hp : |p| ≤ E) (hm : |m| ≤ E)
    (hp' : |p'| ≤ E) (hm' : |m'| ≤ E) :
    |d-(1+Real.sqrt 2)*(p+p')/4+(Real.sqrt 2-1)*(m+m')/4|
      ≤ (1+Real.sqrt 2)*E := by
  have hs : 1 ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg 2
    nlinarith
  have hplus : 0 ≤ (1+Real.sqrt 2)/4 := by linarith
  have hminus : 0 ≤ (Real.sqrt 2-1)/4 := by linarith
  have hpl := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hplus
  have hpu := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 hplus
  have hpl' := mul_le_mul_of_nonneg_left (abs_le.mp hp').1 hplus
  have hpu' := mul_le_mul_of_nonneg_left (abs_le.mp hp').2 hplus
  have hml := mul_le_mul_of_nonneg_left (abs_le.mp hm).1 hminus
  have hmu := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 hminus
  have hml' := mul_le_mul_of_nonneg_left (abs_le.mp hm').1 hminus
  have hmu' := mul_le_mul_of_nonneg_left (abs_le.mp hm').2 hminus
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,
    hpl,hpu,hpl',hpu',hml,hmu,hml',hmu']

-- Error signs attaining each individual inverse row bound.
theorem ricci_sharp_error_rows (E : ℝ) (hE : 0 ≤ E) :
    |(E+E+E+E+E+E)/8| = 3*E/4 ∧
    |(E-(-E))/4| = E/2 ∧
    |(3*E+3*E-(-E)-(-E)-(-E)-(-E))/8| = 5*E/4 ∧
    |E-(1+Real.sqrt 2)*(-E+(-E))/4+(Real.sqrt 2-1)*(E+E)/4| =
      (1+Real.sqrt 2)*E := by
  have hs := Real.sqrt_nonneg 2
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring
  · have h : E-(1+Real.sqrt 2)*(-E+(-E))/4+
        (Real.sqrt 2-1)*(E+E)/4 = (1+Real.sqrt 2)*E := by ring
    rw [h,abs_of_nonneg (by positivity)]

/-! The off-shell optical Taylor determinant, over actual symmetric
two-dimensional screen matrices. This proves the algebra of the
sixth-order coefficient; the Jacobi ODE Taylor theorem is separate. -/
structure Screen where
  a : ℝ
  b : ℝ
  c : ℝ

def screenTrace (T : Screen) : ℝ := T.a+T.c
def screenDet (T : Screen) : ℝ := T.a*T.c-T.b^2
def screenSquare (T : Screen) : ℝ := T.a^2+2*T.b^2+T.c^2
def weylStrength (T : Screen) : ℝ :=
  (T.a-screenTrace T/2)^2+2*T.b^2+(T.c-screenTrace T/2)^2

def opticalC6 (T0 T2 : Screen) : ℝ :=
  screenSquare T0/120-screenTrace T2/40+screenDet T0/36

theorem optical_offshell_c6 (T0 T2 : Screen) :
    opticalC6 T0 T2 =
      screenTrace T0^2/90-screenTrace T2/40-weylStrength T0/180 := by
  unfold opticalC6 screenSquare screenTrace screenDet weylStrength
  ring

theorem optical_recover_weyl (T0 T2 : Screen) :
    weylStrength T0 =
      2*screenTrace T0^2-(9/2)*screenTrace T2-180*opticalC6 T0 T2 := by
  rw [optical_offshell_c6]
  ring

theorem optical_vacuum_c6 (T0 T2 : Screen)
    (h0 : screenTrace T0=0) (h2 : screenTrace T2=0) :
    opticalC6 T0 T2 = -screenSquare T0/180 := by
  have hw : weylStrength T0 = screenSquare T0 := by
    unfold weylStrength
    rw [h0]
    unfold screenSquare
    ring
  rw [optical_offshell_c6,h0,h2,hw]
  ring

-- Exact sixth-order two-scale coefficient and seventh-order error.
def vacuumAreaJet (D r : ℝ) : ℝ := r^2-D*r^6/180

theorem vacuum_two_scale (D r : ℝ) :
    vacuumAreaJet D (2*r)-4*vacuumAreaJet D r = -D*r^6/3 := by
  unfold vacuumAreaJet
  ring

theorem vacuum_noise (r C e1 e2 d1 d2 : ℝ)
    (hr : 0 < r) (h1 : |d1| ≤ C*r^7+e1)
    (h2 : |d2| ≤ C*(2*r)^7+e2) :
    |3*(d2-4*d1)/r^6| ≤ 396*C*r+3*(e2+4*e1)/r^6 := by
  have hp : 0 < r^6 := by positivity
  have h : |3*(d2-4*d1)| ≤ 396*C*r^7+3*(e2+4*e1) := by
    rw [abs_le]
    constructor <;> nlinarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,
      (abs_le.mp h2).1,(abs_le.mp h2).2]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  calc
    |3*(d2-4*d1)| ≤ 396*C*r^7+3*(e2+4*e1) := h
    _ = (396*C*r+3*(e2+4*e1)/r^6)*r^6 := by
      field_simp [ne_of_gt hr] <;> ring

-- Actual action of a constant screen rotation on a trace-free screen.
-- The two real parameters are cosine and sine of half the duality angle.
def rotateWeyl (x y a b : ℝ) : Screen :=
  ⟨(x^2-y^2)*a-2*x*y*b,2*x*y*a+(x^2-y^2)*b,
   -((x^2-y^2)*a-2*x*y*b)⟩

theorem rotate_weyl_strength (x y a b : ℝ) (h : x^2+y^2=1) :
    screenSquare (rotateWeyl x y a b) = screenSquare ⟨a,b,-a⟩ := by
  unfold rotateWeyl screenSquare
  have hh : (x^2+y^2)^2 = 1 := by rw [h]; norm_num
  calc
    _ = 2*(a^2+b^2)*(x^2+y^2)^2 := by ring
    _ = _ := by rw [hh]; ring

-- Off-shell corner fourth-order two-scale estimator.
def cornerJet (L s : ℝ) : ℝ := s^2+L*s^4

theorem corner_two_scale (L s : ℝ) :
    cornerJet L (2*s)-4*cornerJet L s = 12*L*s^4 := by
  unfold cornerJet
  ring

theorem corner_noise (s C e1 e2 d1 d2 : ℝ)
    (hs : 0 < s) (h1 : |d1| ≤ C*s^5+e1)
    (h2 : |d2| ≤ C*(2*s)^5+e2) :
    |(d2-4*d1)/(12*s^4)| ≤ 3*C*s+(e2+4*e1)/(12*s^4) := by
  have hp : 0 < 12*s^4 := by positivity
  have h : |d2-4*d1| ≤ 36*C*s^5+e2+4*e1 := by
    rw [abs_le]
    constructor <;> nlinarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,
      (abs_le.mp h2).1,(abs_le.mp h2).2]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  calc
    |d2-4*d1| ≤ 36*C*s^5+e2+4*e1 := h
    _ = (3*C*s+(e2+4*e1)/(12*s^4))*(12*s^4) := by
      field_simp [ne_of_gt hs] <;> ring

end Nightfall.CSP.V7
