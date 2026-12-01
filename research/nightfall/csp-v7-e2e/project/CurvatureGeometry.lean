import Curvature

namespace Nightfall.CSP.V7.Curvature

abbrev Vec4 := Fin 4 → ℚ
abbrev Vec6 := Fin 6 → ℚ

def wedge (a b : Vec4) : Vec6 :=
  ![a 0*b 1-a 1*b 0, a 0*b 2-a 2*b 0, a 0*b 3-a 3*b 0,
    a 2*b 3-a 3*b 2, a 3*b 1-a 1*b 3, a 1*b 2-a 2*b 1]

-- Lexicographic symmetric upper triangle except the Bianchi-dependent (2,5).
def curvatureBasis : Fin 20 → Fin 6 × Fin 6 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]

def crossEntry (x y : Vec6) (i j : Fin 6) : ℚ :=
  if i=j then x i*y j else x i*y j+x j*y i

def curvatureComponent (p : Fin 20) (a b c d : Vec4) : ℚ :=
  let i := (curvatureBasis p).1
  let j := (curvatureBasis p).2
  let x := wedge a b
  let y := wedge c d
  crossEntry x y i j -
    (if (i=0 ∧ j=3) ∨ (i=1 ∧ j=4) then crossEntry x y 2 5 else 0)

def frame0 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1]

def frame1 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![5/4,3/4,0,0;3/4,5/4,0,0;0,0,1,0;0,0,0,1]

def frame2 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![5/4,0,3/4,0;0,1,0,0;3/4,0,5/4,0;0,0,0,1]

def frame : Fin 3 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![frame0,frame1,frame2]

def directions : Matrix (Fin 9) (Fin 3) ℚ :=
  !![1,0,0;-1,0,0;0,1,0;0,-1,0;0,0,1;0,0,-1;
    3/5,4/5,0;3/5,0,4/5;0,3/5,4/5]

def rowSchedule : Fin 20 → Fin 3 × Fin 9 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 0), (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (1, 8), (2, 0), (2, 2), (2, 4), (2, 7)]

def u (i : Fin 20) : Vec4 :=
  frame (rowSchedule i).1 0

def n (i : Fin 20) : Vec4 :=
  fun a => ∑ s : Fin 3, directions (rowSchedule i).2 s *
    frame (rowSchedule i).1 s.succ a

def k (i : Fin 20) : Vec4 := fun a => u i a+n i a

def e (i : Fin 4) : Vec4 := fun j => if i=j then 1 else 0

def eta (i : Fin 4) : ℚ := if i=0 then -1 else 1

def ricciComponent (i p : Fin 20) : ℚ :=
  ∑ a : Fin 4, eta a*curvatureComponent p (e a) (k i) (e a) (k i)

def observedComponent (i p : Fin 20) : ℚ :=
  (2/3)*curvatureComponent p (u i) (n i) (u i) (n i) -
    (1/6)*ricciComponent i p

-- The literal matrix used by inverse checker agrees with the actual paper
-- observation formula, every row and every curvature component.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matrix_from_geometry : ∀ i p : Fin 20,
    directional i p = observedComponent i p := by decide

def positiveCoefficient (i j : Fin 20) : ℚ :=
  (if i=j then 5/14 else 0) + (if j.val < 6 then 9/84 else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem positive_map_formula : ∀ i j : Fin 20,
    positiveMap i j = positiveCoefficient i j := by decide

end Nightfall.CSP.V7.Curvature
