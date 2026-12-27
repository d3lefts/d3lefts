import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace Triadic

structure Triple (F : Type) where
  x : F
  y : F
  z : F

variable {F : Type} [CommRing F]

def g (a : F) (t : Triple F) : Triple F := ⟨3*t.z+a,t.x,t.y⟩
def inc (t : Triple F) : Triple F := ⟨t.x+1,t.y,t.z⟩
def cylinder (u : Triple F) (s : F) (t : Triple F) : Triple F :=
  ⟨u.x+s*t.x,u.y+s*t.y,u.z+s*t.z⟩

theorem three (a b c : F) (t : Triple F) :
    g a (g b (g c t)) = cylinder ⟨a,b,c⟩ 3 t := by
  simp only [g,cylinder,add_comm]

theorem join (u v t : Triple F) (r s : F) :
    cylinder u r (cylinder v s t) = cylinder (cylinder u r v) (r*s) t := by
  simp only [cylinder, Triple.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem counter (t : Triple F) :
    inc (g 0 t) = g 1 t ∧ inc (inc (g 0 t)) = g 2 t := by
  simp only [inc,g,add_zero,Triple.mk.injEq,and_true,true_and]
  ring

theorem volume_test (a b : ℝ) (ha : 3*a ≤ 1) (hb : 3*b ≤ 1) :
    a+b < 1 := by linarith

structure Vec (K : Type) where
  q0 : K
  q1 : K
  q2 : K
  q3 : K
  q4 : K
  q5 : K
  q6 : K
  q7 : K

variable (a b z : F)

def mix (x y : F) := a*x + b*y
theorem twice (h : a*a+b*b=0) (k : 2*a*b=1) (x y : F) :
    mix a b (mix a b x y) (mix a b y x) = y := by
  unfold mix
  calc
    _ = (a*a+b*b)*x + (2*a*b)*y := by ring
    _ = y := by rw [h,k,zero_mul,zero_add,one_mul]

def o12 (v : Vec F) : Vec F :=
  ⟨mix a b v.q0 v.q2, mix a b v.q1 v.q3, mix a b v.q2 v.q0, mix a b v.q3 v.q1,
   z * v.q4, z * v.q5, 0, 0⟩

def o13 (v : Vec F) : Vec F :=
  ⟨mix a b v.q0 v.q1, mix a b v.q1 v.q0, mix a b v.q2 v.q3, mix a b v.q3 v.q2,
   z * v.q4, 0, z * v.q6, 0⟩

def o21 (v : Vec F) : Vec F :=
  ⟨mix a b v.q0 v.q4, mix a b v.q1 v.q5, z * v.q2, z * v.q3,
   mix a b v.q4 v.q0, mix a b v.q5 v.q1, 0, 0⟩

def o23 (v : Vec F) : Vec F :=
  ⟨mix a b v.q0 v.q1, mix a b v.q1 v.q0, z * v.q2, 0,
   mix a b v.q4 v.q5, mix a b v.q5 v.q4, z * v.q6, 0⟩

def o31 (v : Vec F) : Vec F :=
  ⟨mix a b v.q0 v.q4, z * v.q1, mix a b v.q2 v.q6, z * v.q3,
   mix a b v.q4 v.q0, 0, mix a b v.q6 v.q2, 0⟩

def o32 (v : Vec F) : Vec F :=
  ⟨mix a b v.q0 v.q2, z * v.q1, mix a b v.q2 v.q0, 0,
   mix a b v.q4 v.q6, z * v.q5, mix a b v.q6 v.q4, 0⟩

def five (v : Vec F) := (o13 a b z (o23 a b z (o23 a b z (o13 a b z (o12 a b z v)))))
def seven (v : Vec F) := (o23 a b z (o13 a b z (o13 a b z (o23 a b z (o23 a b z (o13 a b z (o12 a b z v)))))))
def ten (v : Vec F) := (o13 a b z (o21 a b z (o32 a b z (o32 a b z (o21 a b z (o31 a b z (o23 a b z (o23 a b z (o31 a b z (o12 a b z v))))))))))

theorem scale_mix (x y : F) :
    mix a b (z*x) (z*y) = z*mix a b x y := by unfold mix; ring
theorem zero_mix : mix a b 0 0 = 0 := by simp [mix]

variable (v : Vec F) (h : a*a+b*b=0) (k : 2*a*b=1)
include h k

theorem one_clean :
    let w := five a b z v
    w.q4 = 0 ∧ w.q5 = 0 ∧ w.q6 = 0 ∧ w.q7 = 0 := by
  simp only [five, o12, o13, o23, twice a b h k, mul_zero]
  simp

theorem two_clean :
    let w := seven a b z v
    w.q2 = 0 ∧ w.q3 = 0 ∧ w.q4 = 0 ∧ w.q5 = 0 ∧ w.q6 = 0 ∧ w.q7 = 0 := by
  simp only [seven,o12,o13,o23,twice a b h k,mul_zero]
  simp [mix]

set_option maxHeartbeats 850000 in
theorem forced :
    ten a b z v = ⟨0,0,0,0,0,0,0,0⟩ := by
  simp only [ten,o12,o31,o23,o21,o32,o13,Vec.mk.injEq]
  simp only [twice a b h k, scale_mix a b z, zero_mix, mul_zero]
  simp

omit h k in
theorem gate_params (i : F) (sq : i*i= -1) :
    (1+i)*(1+i)+(1-i)*(1-i) = 0 ∧ 2*(1+i)*(1-i) = 4 := by
  constructor
  · calc
      _ = 2 + 2*(i*i) := by ring
      _ = 0 := by rw [sq]; ring
  · calc
      _ = 2 - 2*(i*i) := by ring
      _ = 4 := by rw [sq]; ring

omit h k in
theorem zeno_loss (t : ℝ) : (1-t)+(1-t^2)/2 ≤ 2*(1-t) := by
  nlinarith [sq_nonneg (1-t)]

omit h k in
theorem local_bound (p e : ℝ) (lo : 1-e ≤ p) (hi : p ≤ 3*e) :
    1/4 ≤ e := by linarith

end Triadic

#print axioms Triadic.three
#print axioms Triadic.join
#print axioms Triadic.counter
#print axioms Triadic.volume_test
#print axioms Triadic.twice
#print axioms Triadic.gate_params
#print axioms Triadic.one_clean
#print axioms Triadic.two_clean
#print axioms Triadic.forced
#print axioms Triadic.zeno_loss
#print axioms Triadic.local_bound
