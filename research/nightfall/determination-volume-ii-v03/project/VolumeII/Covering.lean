import VolumeII.Base
/-! Chapter 19. Incidences in the links of a cover, including the exceptional
seven-point lower bound. Degree is counted in the original family. -/
namespace VolumeII.Covering
open Finset
abbrev P := Fin 8
abbrev S := Finset P
def degree (B : Finset S) (s : S) := (B.filter fun b => s ⊆ b).card
def out (s : S) := (univ : S) \ s

def Cover (k : ℕ) (B : Finset S) :=
  (∀ b ∈ B, b.card = k) ∧ ∀ s : S, s.card = 4 → ∃ b ∈ B, s ⊆ b

theorem outsize (s : S) : (out s).card = 8-s.card := by
  simp [out,card_sdiff_of_subset,P]
theorem fresh {x : P} {s : S} (h : x ∈ out s) : (insert x s).card = s.card+1 :=
  card_insert_of_notMem (mem_sdiff.mp h).2

variable {k : ℕ} {B : Finset S}
theorem incidence (h : Cover k B) (s : S) :
    ∑ x ∈ out s, degree B (insert x s) = (k-s.card)*degree B s := by
  have e (x : P) : degree B (insert x s) =
      ∑ b ∈ B, if insert x s ⊆ b then 1 else 0 := by simp [degree]
  simp_rw [e]
  rw [sum_comm]
  have eq : (k-s.card)*degree B s = ∑ b ∈ B, if s ⊆ b then k-s.card else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]; rfl
  rw [eq]
  apply sum_congr rfl
  intro b hb
  by_cases a : s ⊆ b
  · have f : ((out s).filter (fun x => insert x s ⊆ b)) = b \ s := by
      ext x
      simp [out,insert_subset_iff,a,and_comm]
    rw [sum_boole,f,card_sdiff_of_subset a,h.1 b hb,ite_eq_left a]
    simp
  · simp [insert_subset_iff,a]

def LB (B : Finset S) (r n : ℕ) := ∀ s : S, s.card = r → n ≤ degree B s

theorem seeds (h : Cover k B) : LB B 4 1 := by
  intro s m
  obtain ⟨b,a,e⟩ := h.2 s m
  exact card_pos.mpr ⟨b,mem_filter.mpr ⟨a,e⟩⟩

theorem descent (h : Cover k B) {r n l : ℕ} (b : LB B (r+1) n)
    (arith : ∀ u : ℕ, (8-r)*n ≤ (k-r)*u → l ≤ u) : LB B r l := by
  intro s e
  have g := sum_le_sum (s:=out s) (fun x hx => b (insert x s) (by rw [fresh hx,e]))
  rw [incidence h,sum_const,smul_eq_mul,outsize,e] at g
  exact arith _ g

theorem without (h : Cover k B) {s : S} {x : P} (a : x ∈ out s) :
    (∑ y ∈ out (insert x s), degree B (insert y s)) + degree B (insert x s) =
      (k-s.card)*degree B s := by
  rw [←incidence h]
  unfold out
  rw [sdiff_insert]
  exact sum_erase_add _ _ a

theorem degree_pair (h : Cover 5 B) : LB B 2 6 :=
  descent h (r:=2) (n:=3) (descent h (r:=3) (seeds h) (by intro;omega)) (by intro;omega)

theorem pair_cap (h : Cover 5 B) (s : S) (size : s.card = 2)
    (x : P) (m : x ∈ out s) :
    degree B (insert x s) + 9 ≤ 2*degree B s := by
  have d3 : LB B 3 3 := descent h (r:=3) (seeds h) (by intro;omega)
  have n := fresh m
  have a := without h m
  have b := incidence h (insert x s)
  have d := degree_pair h s size
  have f : ∀ y ∈ out (insert x s), y ∈ out s := fun y hy =>
    mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_sdiff.mp hy).2 (mem_insert_of_mem e)⟩
  have lo := sum_le_sum (s:=out (insert x s)) (fun y hy => d3 (insert y s)
    (by rw [fresh (f y hy),size]))
  rw [sum_const,smul_eq_mul,outsize] at lo
  have each (y : P) (hy : y ∈ out (insert x s)) :
      4 + degree B (insert y (insert x s)) ≤ 2*degree B (insert y s) := by
    have q : x ∈ out (insert y s) := by
      have zy := (mem_sdiff.mp hy).2
      have zx := (mem_sdiff.mp m).2
      exact mem_sdiff.mpr ⟨mem_univ _,by simp only [mem_insert] at *; tauto⟩
    have t := without h q
    have l := sum_le_sum (s:=out (insert x (insert y s))) (fun i hi =>
      seeds h (insert i (insert y s)) (by
        have u : i ∈ out (insert y s) := mem_sdiff.mpr ⟨mem_univ _,fun e =>
          (mem_sdiff.mp hi).2 (mem_insert_of_mem e)⟩
        rw [fresh u,fresh (f y hy),size]))
    rw [sum_const,smul_eq_mul,outsize,fresh q,fresh (f y hy),size] at l
    rw [fresh (f y hy),size] at t
    rw [insert_comm y x]
    omega
  have lim := sum_le_sum each
  rw [sum_add_distrib,←mul_sum,b,sum_const,smul_eq_mul,outsize] at lim
  rw [size] at a
  rw [n,size] at lo lim
  omega

theorem seven (h : Cover 5 B) : LB B 1 12 := by
  intro s size
  by_contra! small
  have a := incidence h s
  rw [size] at a
  have only (x : P) (m : x ∈ out s) : degree B (insert x s) = 6 := by
    have p := fresh m
    have lim := sum_le_sum (s:=out (insert x s)) (fun y hy =>
      pair_cap h (insert y s) (by
        have e : y ∈ out s := mem_sdiff.mpr ⟨mem_univ _,fun e =>
          (mem_sdiff.mp hy).2 (mem_insert_of_mem e)⟩
        rw [fresh e,size]) x (by
          have zy := (mem_sdiff.mp hy).2
          have zx := (mem_sdiff.mp m).2
          exact mem_sdiff.mpr ⟨mem_univ _,by simp only [mem_insert] at *; tauto⟩))
    have u := without h m
    have eq (y : P) : insert x (insert y s) = insert y (insert x s) := insert_comm ..
    rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,outsize] at lim
    simp_rw [eq] at lim
    rw [incidence h,p,size] at lim
    rw [size] at u
    have d := degree_pair h _ (p.trans (by omega))
    omega
  rw [sum_congr rfl only,sum_const,smul_eq_mul,outsize,size] at a
  omega

theorem empty_lb {n : ℕ} (h : LB B 0 n) : n ≤ B.card := by
  simpa [degree] using h ∅ rfl

theorem five (h : Cover 5 B) : 20 ≤ B.card :=
  empty_lb (descent h (r:=0) (seven h) (by intro;omega))

theorem six (h : Cover 6 B) : 7 ≤ B.card := by
  have t : LB B 3 2 := descent h (r:=3) (seeds h) (by intro;omega)
  have u : LB B 2 3 := descent h (r:=2) t (by intro;omega)
  have v : LB B 1 5 := descent h (r:=1) u (by intro;omega)
  exact empty_lb (descent h (r:=0) v (by intro;omega))

theorem seven_roster (h : Cover 7 B) : 5 ≤ B.card := by
  have t : LB B 3 2 := descent h (r:=3) (seeds h) (by intro;omega)
  have u : LB B 2 3 := descent h (r:=2) t (by intro;omega)
  have v : LB B 1 4 := descent h (r:=1) u (by intro;omega)
  exact empty_lb (descent h (r:=0) v (by intro;omega))

theorem four (h : Cover 4 B) : 70 ≤ B.card := by
  have t : LB B 3 5 := descent h (r:=3) (seeds h) (by intro;omega)
  have u : LB B 2 15 := descent h (r:=2) t (by intro;omega)
  have v : LB B 1 35 := descent h (r:=1) u (by intro;omega)
  exact empty_lb (descent h (r:=0) v (by intro;omega))

theorem eight (h : Cover 8 B) : 1 ≤ B.card := by
  obtain ⟨b,hb,_⟩ := h.2 {0,1,2,3} (by decide)
  exact card_pos.mpr ⟨b,hb⟩
end VolumeII.Covering
