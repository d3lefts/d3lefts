import Std
/- NIGHTFALL Research · Edition 22. Finite obstruction logic.
The predicate Covered is the threshold-level separation criterion. A pair
of incompatible inputs is represented by its set of distinguishing labels.
Finite rank below is supplied abstractly, for example by cardinality.
No result here assumes a decision procedure for quantum-state realizability. -/
namespace Nightfall
universe u v w
abbrev Menu (I : Type u) := I → Prop
variable {I : Type u}
def Inside (a b : Menu I) : Prop := ∀ i, a i → b i
def Hits (a b : Menu I) : Prop := ∃ i, a i ∧ b i
def Pass (E : Menu I → Prop) (U : Menu I) : Prop := ∀ e, E e → Hits U e
def Core (E : Menu I → Prop) (e : Menu I) : Prop :=
  E e ∧ ∀ f, E f → Inside f e → Inside e f
def Block (E : Menu I → Prop) := Core (Pass E)
def Ranked (r : Menu I → Nat) : Prop :=
  ∀ a b, Inside a b → ¬ Inside b a → r a < r b
theorem monoHit {e f u : Menu I} (h : Inside e f) (t : Hits u e) : Hits u f := by
  obtain ⟨i,p,q⟩ := t
  exact ⟨i,p,h i q⟩
theorem monoPass {E : Menu I → Prop} {u v : Menu I} (h : Inside u v)
    (p : Pass E u) : Pass E v := by
  intro e he
  obtain ⟨i, hu, hi⟩ := p e he
  exact ⟨i,h i hu,hi⟩
theorem hasCore (r : Menu I → Nat) (hr : Ranked r) (E : Menu I → Prop)
    (u : Menu I) (hu : E u) : ∃ e, Core E e ∧ Inside e u := by
  suffices H : ∀ n : Nat, ∀ v, r v ≤ n → E v → ∃ e, Core E e ∧ Inside e v from
    H (r u) u (Nat.le_refl _) hu
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hn hv
    by_cases h : ∃ f, E f ∧ Inside f v ∧ ¬ Inside v f
    · obtain ⟨f,hf,hs,ht⟩ := h
      obtain ⟨e,he,hsub⟩ := ih (r f) (Nat.lt_of_lt_of_le (hr f v hs ht) hn)
        f (Nat.le_refl _) hf
      exact ⟨e,he,fun i t => hs i (hsub i t)⟩
    · refine ⟨v, ⟨hv, ?_⟩, fun _ t => t⟩
      intro f a b
      exact Classical.byContradiction (fun z => h ⟨f,a,b,z⟩)
theorem corePass (r : Menu I → Nat) (hr : Ranked r) (E : Menu I → Prop)
    (u : Menu I) : Pass (Core E) u ↔ Pass E u := by
  constructor
  · intro p f hf
    obtain ⟨e,a,b⟩ := hasCore r hr E f hf
    exact monoHit b (p e a)
  · exact fun p e he => p e he.1
theorem doublePass (E : Menu I → Prop) (e : Menu I) :
    Pass (Pass E) e ↔ ∃ f, E f ∧ Inside f e := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have hc : Pass E (fun i => ¬ e i) := by
      intro f hf
      apply Classical.byContradiction
      intro no
      exact bad ⟨f,hf,fun i hi => Classical.byContradiction (fun ni => no ⟨i,ni,hi⟩)⟩
    obtain ⟨i,a,b⟩ := h _ hc
    exact b a
  · rintro ⟨f,hf,s⟩ u hu
    obtain ⟨i,a,b⟩ := hu f hf
    exact ⟨i,s i b,a⟩
theorem blockerTwice (r : Menu I → Nat) (hr : Ranked r) (E : Menu I → Prop) :
    Block (Block E) = Core E := by
  have h : Pass (Block E) = Pass (Pass E) :=
    funext fun u => propext (corePass r hr (Pass E) u)
  unfold Block at *
  rw [h]
  funext e
  apply propext
  constructor
  · rintro ⟨p,m⟩
    obtain ⟨f,hf,s⟩ := (doublePass E e).mp p
    have w : Inside e f := m f ((doublePass E f).mpr ⟨f,hf,fun _ a => a⟩) s
    have eq : f = e := funext fun i => propext ⟨s i,w i⟩
    exact ⟨eq ▸ hf,fun g hg => m g ((doublePass E g).mpr ⟨g,hg,fun _ a => a⟩)⟩
  · rintro ⟨he,m⟩
    refine ⟨(doublePass E e).mpr ⟨e,he,fun _ a => a⟩,?_⟩
    intro g hg s
    obtain ⟨f,hf,z⟩ := (doublePass E g).mp hg
    exact fun i hi => z i (m f hf (fun j a => s j (z j a)) i hi)
theorem sameCore (r : Menu I → Nat) (hr : Ranked r) (E F : Menu I → Prop)
    (h : Pass E = Pass F) : Core E = Core F := by
  have hp : Block E = Block F := congrArg Core h
  rw [←blockerTwice r hr E, ←blockerTwice r hr F, hp]
def Budget (P : Menu I → Prop) (c : Menu I → Nat) (b : Nat) :=
  ∃ U, P U ∧ c U ≤ b
theorem priceProbe (E : Menu I → Prop) (U : Menu I) (c : Menu I → Nat)
    (b : Nat) (h : ∀ V, c V ≤ b ↔ Inside V U) :
    Budget (Pass E) c b ↔ Pass E U := by
  constructor
  · rintro ⟨V,p,v⟩
    exact monoPass ((h V).mp v) p
  · exact fun p => ⟨U,p,(h U).mpr (fun _ t => t)⟩
theorem certifyPrice (E F : Menu I → Prop) (c : Menu I → Nat) (b : Nat)
    (sub : ∀ f, F f → E f) (failure : ¬ Budget (Pass F) c b) :
    ¬ Budget (Pass E) c b := by
  rintro ⟨u,p,l⟩
  exact failure ⟨u,fun e a => p e (sub e a),l⟩
def Erase (U D : Menu I) : Menu I := fun i => U i ∧ ¬ D i
def Residual (E : Menu I → Prop) (loss : Menu I → Prop) (e : Menu I) :=
  ∃ f D, E f ∧ loss D ∧ e = Erase f D
theorem damage (E loss : Menu I → Prop) (U : Menu I) :
    Pass (Residual E loss) U ↔ ∀ D, loss D → Pass E (Erase U D) := by
  constructor
  · intro p d hd f hf
    obtain ⟨i,u,v,w⟩ := p _ ⟨f,d,hf,hd,rfl⟩
    exact ⟨i,⟨u,w⟩,v⟩
  · rintro h e ⟨f,d,a,b,rfl⟩
    obtain ⟨i,⟨u,w⟩,v⟩ := h d b f a
    exact ⟨i,u,v,w⟩
variable {X : Type v} {Y : Type w}
def Separates (D : I → X → Y) (x z : X) : Menu I := fun i => D i x ≠ D i z
def Critical {A : Type} (D : I → X → Y) (g : X → A) (e : Menu I) :=
  ∃ x z, g x ≠ g z ∧ e = Separates D x z
theorem recovery {A : Type} (D : I → X → Y) (g : X → A) (U : Menu I) :
    Pass (Critical D g) U ↔ ∀ x z, (∀ i, U i → D i x = D i z) → g x = g z := by
  constructor
  · intro h x z p
    apply Classical.byContradiction
    intro n
    obtain ⟨i,a,b⟩ := h _ ⟨x,z,n,rfl⟩
    exact b (p i a)
  · rintro h e ⟨x,z,n,rfl⟩
    apply Classical.byContradiction
    intro nh
    exact n (h x z (fun i t => Classical.byContradiction (fun b => nh ⟨i,t,b⟩)))
end Nightfall
#print axioms Nightfall.recovery
#print axioms Nightfall.blockerTwice
#print axioms Nightfall.sameCore
#print axioms Nightfall.priceProbe
#print axioms Nightfall.damage
#print axioms Nightfall.certifyPrice

/- A profile on a finite menu has finitely many attained values, even
if its numerical entries are real suprema. Relabel them by ranks, preserving
zero, order and equality. "load" below is an arbitrary nonnegative rank table.
Its downward envelope is the clean risk at the complementary purchase. -/
namespace Nightfall
variable {I : Type u}
def Rising (p : Menu I → Nat) : Prop := ∀ a b, Inside a b → p a ≤ p b
def Jump (p : Menu I → Nat) (a : Menu I) :=
  0 < p a ∧ ∀ b, Inside b a → ¬Inside a b → p b < p a
def Envelope (p weight : Menu I → Nat) : Prop :=
  ∀ a n, p a ≤ n ↔ ∀ b, Inside b a → weight b ≤ n
theorem forcedRow {p weight : Menu I → Nat} (h : Envelope p weight)
    (e : Menu I) (j : Jump p e) : weight e = p e := by
  have hw : ∀ b, weight b ≤ p b :=
    fun b => (h b _).mp (Nat.le_refl _) b (fun _ a => a)
  apply Nat.le_antisymm (hw e)
  apply Classical.byContradiction
  intro bad
  have lb := j.1
  have le : p e ≤ p e - 1 := by
    apply (h e _).mpr
    intro b s
    by_cases back : Inside e b
    · have eq : e = b := funext fun i => propext ⟨back i,s i⟩
      subst b
      omega
    · have hb := hw b
      have ht := j.2 b s back
      omega
  omega
theorem enoughRows (r : Menu I → Nat) (hr : Ranked r) (p weight : Menu I → Nat)
    (a : Rising p) (l : ∀ e, weight e ≤ p e)
    (b : ∀ e, Jump p e → weight e = p e) : Envelope p weight := by
  intro e n
  constructor
  · exact fun h f s => Nat.le_trans (l f) (Nat.le_trans (a f e s) h)
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨f,⟨hf,m⟩,s⟩ := hasCore r hr (fun x => n < p x) e (Nat.lt_of_not_ge bad)
    have j : Jump p f := by
      refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hf,?_⟩
      intro u t uoff
      have low : p u ≤ n := Nat.le_of_not_lt (fun hh => uoff (m u hh t))
      exact Nat.lt_of_le_of_lt low hf
    have k := h f s
    rw [b f j] at k
    exact Nat.not_lt_of_ge k hf
theorem certificateFromJumps (r : Menu I → Nat) (hr : Ranked r)
    (p : Menu I → Nat) (a : Rising p) :
    ∃ w, Envelope p w ∧ ∀ e, (0 < w e ↔ Jump p e) := by
  classical
  let w : Menu I → Nat := fun e => if Jump p e then p e else 0
  refine ⟨w,enoughRows r hr p w a ?_ ?_,?_⟩
  · intro e
    simp only [w]
    split <;> omega
  · intro e h
    simp [w,h]
  · intro e
    by_cases j : Jump p e
    · simp [w,j,j.1]
    · simp [w,j]
theorem thresholdCrossing (n d : Nat) :
    16*(d+4*n)>120*n ↔ 7*n<2*d := by omega
end Nightfall
#print axioms Nightfall.forcedRow
#print axioms Nightfall.enoughRows
#print axioms Nightfall.certificateFromJumps
#print axioms Nightfall.thresholdCrossing

