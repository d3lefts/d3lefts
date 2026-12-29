import VolumeII.Dynamics

/-! Volume II, p. 44. Walk weights are newest first, matching Dynamics.backlog.
An edge represents one permitted cycle of interruption and service. Its
weight is the exact net increment before clipping at zero. Parallel edges
are allowed. The source vertex fixes which closed walks are reachable. -/

namespace VolumeII.Dynamics
namespace Graph

structure Model (V E : Type) where
  src : E → V
  dst : E → V
  weight : E → ℝ

variable {V E : Type} {G : Model V E} {s u v : V} {p q : List ℝ}

inductive Walk (G : Model V E) (s : V) : V → List ℝ → Prop
  | nil : Walk G s s []
  | step (e : E) {w : List ℝ} (h : Walk G s (G.src e) w) :
      Walk G s (G.dst e) (G.weight e :: w)

theorem compose (a : Walk G s u p) (b : Walk G u v q) : Walk G s v (q ++ p) := by
  induction b with
  | nil => exact a
  | step e _ ih => exact .step e ih

theorem split_walk {w : List ℝ} (h : Walk G s v w) (eq : w = q ++ p) :
    ∃ t, Walk G s t p ∧ Walk G t v q := by
  induction h generalizing q with
  | nil =>
    cases q with
    | nil =>
      have a : p = [] := eq.symm
      subst p
      exact ⟨_,.nil,.nil⟩
    | cons => simp at eq
  | step e h ih =>
    cases q with
    | nil =>
      rw [List.nil_append] at eq
      subst p
      exact ⟨_,.step e h,.nil⟩
    | cons x q =>
      obtain ⟨rfl,b⟩ := List.cons.inj eq
      obtain ⟨t,f,g⟩ := ih b
      exact ⟨t,f,.step e g⟩

def Reached (G : Model V E) (s u : V) := ∃ w, Walk G s u w
def NoGain (G : Model V E) (s : V) :=
  ∀ u, Reached G s u → ∀ w, Walk G u u w → w.sum ≤ 0
def Fits (G : Model V E) (s : V) (C : ℝ) :=
  ∀ v w, Walk G s v w → backlog w ≤ C

theorem repeated (a : Walk G s u p) (b : Walk G u u q) (n : ℕ) :
    ∃ w, Walk G s u w ∧ w.sum = p.sum + (n : ℝ) * q.sum := by
  induction n with
  | zero => exact ⟨p,a,by simp⟩
  | succ n ih =>
    obtain ⟨w,h,e⟩ := ih
    refine ⟨q ++ w,compose h b,?_⟩
    rw [List.sum_append,e,Nat.cast_succ]
    ring

theorem suffix_test (G : Model V E) (s : V) (C : ℝ) :
    Fits G s C ↔ ∀ u, Reached G s u → ∀ v w, Walk G u v w → w.sum ≤ C := by
  constructor
  · rintro h u ⟨q,g⟩ v p a
    exact (suffix _ _).mp (h _ _ (compose g a)) p q rfl
  · intro h v w g
    apply (suffix w C).mpr
    intro a b eq
    obtain ⟨u,f,k⟩ := split_walk g eq
    exact h u ⟨b,f⟩ _ _ k

theorem no_gain {C : ℝ} (h : Fits G s C) : NoGain G s := by
  intro u reach q b
  by_contra! pos
  obtain ⟨n,hn⟩ := exists_nat_gt (C / q.sum)
  obtain ⟨w,g,eq⟩ := repeated (.nil : Walk G u u []) b n
  have small := (suffix_test ..).mp h u reach _ w g
  rw [eq,List.sum_nil,zero_add] at small
  exact (not_lt.mpr small) ((div_lt_iff₀ pos).mp hn)

/- A shortest walk of at least the given weight cannot visit any vertex
twice. The certificate S stores a splitting point at every visited vertex. -/
theorem distinct_visits (ng : NoGain G s) (start : Reached G s u)
    (w : Walk G u v p)
    (short : ∀ q, Walk G u v q → p.sum ≤ q.sum → p.length ≤ q.length) :
    ∃ S : Finset V, p.length + 1 ≤ S.card ∧
      ∀ i ∈ S, ∃ a b, Walk G u i a ∧ Walk G i v b ∧ p = b ++ a := by
  classical
  induction w with
  | nil =>
    refine ⟨{u},by simp,?_⟩
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨[],[],.nil,.nil,rfl⟩
  | @step e p w ih =>
    have prior : ∀ q, Walk G u (G.src e) q → p.sum ≤ q.sum → p.length ≤ q.length := by
      intro q a b
      have h := short _ (.step e a) (by simp only [List.sum_cons]; linarith)
      simpa using h
    obtain ⟨S,card,parts⟩ := ih prior
    have fresh : G.dst e ∉ S := by
      intro seen
      obtain ⟨a,b,ha,hb,eq⟩ := parts _ seen
      obtain ⟨z,hz⟩ := start
      have c := ng _ ⟨_,compose hz ha⟩ _ (.step e hb)
      have le : (G.weight e :: p).sum ≤ a.sum := by
        rw [eq,List.sum_cons,List.sum_append]
        rw [List.sum_cons] at c
        linarith
      have d := short _ ha le
      rw [eq,List.length_cons,List.length_append] at d
      omega
    refine ⟨insert (G.dst e) S,?_,?_⟩
    · rw [Finset.card_insert_of_notMem fresh,List.length_cons]
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with hi|hi
      · subst i
        exact ⟨_,[],.step e w,.nil,rfl⟩
      · obtain ⟨a,b,ha,hb,eq⟩ := parts _ hi
        exact ⟨a,G.weight e :: b,ha,.step e hb,congrArg (List.cons (G.weight e)) eq⟩

theorem shorten [Fintype V] (ng : NoGain G s) (start : Reached G s u)
    (w : Walk G u v p) :
    ∃ q, Walk G u v q ∧ p.sum ≤ q.sum ∧ q.length < Fintype.card V := by
  classical
  let good := fun n : ℕ => ∃ q : List ℝ, Walk G u v q ∧ p.sum ≤ q.sum ∧ q.length = n
  have exists_good : ∃ n, good n := ⟨_,p,w,le_rfl,rfl⟩
  obtain ⟨q,hq,le,eq⟩ := Nat.find_spec exists_good
  have short (a : List ℝ) (ha : Walk G u v a) (h : q.sum ≤ a.sum) : q.length ≤ a.length := by
    rw [eq]
    exact Nat.find_min' exists_good ⟨a,ha,le.trans h,rfl⟩
  obtain ⟨S,c,_⟩ := distinct_visits ng start hq short
  exact ⟨q,hq,le,c.trans (Finset.card_le_univ S)⟩

theorem finite_test [Fintype V] (G : Model V E) (s : V) (C : ℝ) :
    Fits G s C ↔ NoGain G s ∧
      ∀ u, Reached G s u → ∀ v w, Walk G u v w → w.length < Fintype.card V → w.sum ≤ C := by
  constructor
  · intro h
    exact ⟨no_gain h,fun u a v w b _ => (suffix_test ..).mp h u a v w b⟩
  · rintro ⟨ng,h⟩
    apply (suffix_test ..).mpr
    intro u a v p b
    obtain ⟨q,g,le,size⟩ := shorten ng a b
    exact le.trans (h u a v q g size)

theorem length_bound [Fintype E] (w : Walk G u v p) :
    p.sum ≤ (p.length : ℝ) * ∑ e, |G.weight e| := by
  induction w with
  | nil => simp
  | step e _ ih =>
    have h : G.weight e ≤ ∑ i, |G.weight i| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |G.weight i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
    rw [List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    linarith

theorem bounded_iff [Fintype V] [Fintype E] (G : Model V E) (s : V) :
    (∃ C, Fits G s C) ↔ NoGain G s := by
  constructor
  · rintro ⟨C,h⟩
    exact no_gain h
  · intro ng
    refine ⟨(Fintype.card V : ℝ) * ∑ e, |G.weight e|, (finite_test ..).mpr ⟨ng,?_⟩⟩
    intro u _ v p h small
    exact (length_bound h).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small.le)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))

end Graph
end VolumeII.Dynamics
