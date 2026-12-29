import VolumeII.Stationary
import Mathlib.Tactic.Abel

/-! Executable semantics for Corollary 18.3, and message prices on physical
words for Theorem 19.1. The schedules have no access to a failure oracle.
Each history fixes the effective contacts as a function of prior actions.
The history may encode stationary outages or changes at command slots. -/
namespace VolumeII.Network
open Plant Cuts Finset

/-- A passive tick is none. A call is some installed label. -/
abbrev Act := Option L
abbrev Actions := List Act
abbrev Response := Actions → L → J → Bool

/-- The accumulator of actions is in reverse order, most recent first. -/
def evolve (h : Response) (past : Actions) (z : State) : Act → State
  | none => tick z
  | some i => call (h past i) z

def record (h : Response) (past : Actions) (z : State) : Actions → List T
  | [] => [z.c]
  | a :: w => z.c :: record h (a :: past) (evolve h past z a) w

def origin : State := ⟨0,fun _ => 0,fun _ => 0,fun _ => 0⟩
def difference (z y : State) : State :=
  ⟨z.c-y.c,fun i => z.s i-y.s i,fun i => z.x i-y.x i,fun i => z.y i-y.y i⟩

theorem difference_zero (z y : State) : difference z y = origin → z = y := by
  cases z
  cases y
  simp only [difference,origin,State.mk.injEq,sub_eq_zero]
  rintro ⟨a,b,c,d⟩
  exact ⟨a,funext (fun i => sub_eq_zero.mp (congrFun b i)),
    funext (fun i => sub_eq_zero.mp (congrFun c i)),
    funext (fun i => sub_eq_zero.mp (congrFun d i))⟩

theorem linear_step (h : Response) (p : Actions) (z y : State) (a : Act) :
    evolve h p (difference z y) a = difference (evolve h p z a) (evolve h p y a) := by
  cases a with
  | none =>
    simp only [evolve,tick,difference,State.mk.injEq]
    refine ⟨by abel,trivial,?_,?_⟩ <;> funext i <;> abel
  | some i =>
    simp only [evolve,call,difference,State.mk.injEq]
    refine ⟨trivial,?_,?_,trivial⟩ <;> funext j <;> split <;> abel

theorem zero_step (h : Response) (p : Actions) (a : Act) :
    evolve h p origin a = origin := by
  cases a <;> simp [evolve,tick,call,origin]

theorem trace_kernel (h : Response) (past : Actions) (z y : State) (w : Actions) :
    record h past z w = record h past y w ↔
      record h past (difference z y) w = record h past origin w := by
  induction w generalizing past z y with
  | nil => simp [record,difference,origin,sub_eq_zero]
  | cons a w ih =>
    simp only [record,List.cons.injEq,linear_step,zero_step]
    exact and_congr (show z.c = y.c ↔ z.c-y.c = 0 from sub_eq_zero.symm) (ih _ _ _)

/-- Center reads are free. The observer may branch or issue an action at
each node and may stop at different times on different paths. -/
inductive Strategy where
  | halt
  | inspect (next : T → Strategy)
  | issue (a : Act) (next : Strategy)

def walk (h : Response) (past : Actions) (z : State) : Strategy → Actions
  | .halt => []
  | .inspect f => walk h past z (f z.c)
  | .issue a r => a :: walk h (a::past) (evolve h past z a) r

def quietPath : Strategy → Actions
  | .halt => []
  | .inspect f => quietPath (f 0)
  | .issue a r => a :: quietPath r

theorem quiet_walk (r : Strategy) (h : Response) (p : Actions) :
    walk h p origin r = quietPath r := by
  induction r generalizing p with
  | halt => rfl
  | inspect f ih => exact ih 0 p
  | issue a r ih => rw [walk,zero_step,ih,quietPath]

theorem same_walk (r : Strategy) (h : Response) (p : Actions) (z : State)
    (e : record h p z (quietPath r) = record h p origin (quietPath r)) :
    walk h p z r = quietPath r := by
  induction r generalizing p z with
  | halt => rfl
  | inspect f ih =>
    have c : z.c = 0 := by
      cases eq : quietPath (.inspect f) <;> rw [eq,record,record] at e <;>
        exact (List.cons.inj e).1
    rw [walk,c,quietPath]
    exact ih 0 p z e
  | issue a r ih =>
    rw [quietPath,record,record,zero_step] at e
    rw [walk,quietPath,ih _ _ (List.cons.inj e).2]

def predetermined : Actions → Strategy
  | [] => .halt
  | a::w => .issue a (predetermined w)

theorem always (w : Actions) (h : Response) (p : Actions) (z : State) :
    walk h p z (predetermined w) = w := by
  induction w generalizing p z with
  | nil => rfl
  | cons a w ih => rw [predetermined,walk,ih]

def AdaptiveRecovery (H : Set Response) (budget : Actions → Prop) : Prop :=
  ∃ r : Strategy, (∀ h ∈ H, ∀ z, budget (walk h [] z r)) ∧
    ∀ h ∈ H, ∀ z y, walk h [] z r = walk h [] y r →
      record h [] z (walk h [] z r) = record h [] y (walk h [] y r) → z = y

def FixedRecovery (H : Set Response) (budget : Actions → Prop) : Prop :=
  ∃ w, budget w ∧ ∀ h ∈ H, Function.Injective (fun z => record h [] z w)

/-- The same admissible word suffices for every permitted history. The budget
can be a charge cap, a total deadline, or a conjunction of both. -/
theorem physical_feedback (H : Set Response) (ne : H.Nonempty) (budget : Actions → Prop) :
    AdaptiveRecovery H budget ↔ FixedRecovery H budget := by
  constructor
  · rintro ⟨r,b,ok⟩
    obtain ⟨h₀,m⟩ := ne
    refine ⟨quietPath r,by simpa only [quiet_walk] using b h₀ m origin,?_⟩
    intro h hm z y e
    have silent := (trace_kernel h [] z y (quietPath r)).mp e
    have f := same_walk r h [] (difference z y) silent
    apply difference_zero
    apply ok h hm
    · rw [f,quiet_walk]
    · rwa [f,quiet_walk]
  · rintro ⟨w,b,inj⟩
    refine ⟨predetermined w,?_,?_⟩
    · intro h _ z
      rwa [always]
    · intro h hm z y _ e
      rw [always,always] at e
      exact inj h hm e


/-- The message selects a list of timed calls, and the decoder must recover
every preparation under every compatible stationary survivor set. -/
def PhysicalNotice (m b : ℕ) : Prop :=
  ∃ A : Finset Cuts.Plan, A.card ≤ m ∧ (∀ w ∈ A, w.length ≤ b) ∧
    ∀ s : Mask, 4 ≤ s.card → ∃ w ∈ A, CanRecover (w.map (fire sᶜ))

theorem required_roster (w : Cuts.Plan) (s : Mask) (n : s.card = 4)
    (h : CanRecover (w.map (fire sᶜ))) :
    s ⊆ Covering.roster (atLabel w) := by
  intro i mi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  let F := insert i sᶜ
  have k : F.card = 5 := by
    unfold F;rw [card_insert_of_notMem (by simpa),card_compl,n];rfl
  obtain ⟨j,eq⟩ := all_five F (mem_powersetCard.mpr ⟨subset_univ _,k⟩)
  by_contra! few
  obtain ⟨q,sub,card⟩ := exists_superset_card_eq
    (show (atLabel w i).card ≤ 1 by omega) (by decide)
  obtain ⟨r,rfl⟩ := card_eq_one.mp card
  apply (recovery _).mp ((wait_optimal _).mp h)
  refine ⟨j,r,?_⟩
  intro a ma hit
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma
  simp only [fire,decide_eq_true_eq,eq,F] at hit
  have d := (mem_insert.mp hit.1).resolve_right hit.2
  exact mem_singleton.mp (sub (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mp,beq_iff_eq.mpr d⟩,rfl⟩)))

theorem serve_roster (s r live : Mask) (n : s.card = 4) (a : s ⊆ r) (b : s ⊆ live) :
    CanRecover ((useTwice r).map (fire liveᶜ)) := by
  rw [wait_optimal,recovery]
  rintro ⟨j,t,one⟩
  have d := card_union_add_card_inter (contacts j) s
  have u : (contacts j ∪ s).card ≤ 8 := card_le_univ _
  have l := large j
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (contacts j ∩ s).card by omega)
  obtain ⟨v,x⟩ := mem_inter.mp m
  have f (q : Fin 3) (h : q = 0 ∨ q = 1) : (q : T) = t := by
    have p : (q,i) ∈ useTwice r := by
      rcases h with rfl|rfl <;> simp [useTwice,a x]
    exact one (fire liveᶜ (q,i)) (List.mem_map_of_mem p) (by simp [fire,v,b x])
  exact (show (0:T) ≠ 1 by decide) ((f 0 (.inl rfl)).trans (f 1 (.inr rfl)).symm)

/-- Theorem 19.1 directly for the installed plant and recoverable words. -/
theorem physical_notice (k b m : ℕ) (a : 4 ≤ k) (d : k ≤ 8)
    (l : 2*k ≤ b) (u : b ≤ 2*k+1) :
    PhysicalNotice m b ↔ Covering.messages k ≤ m := by
  classical
  rw [← Covering.theorem19_1 k b m a d l u,Covering.message_iff k b m d l u]
  constructor
  · rintro ⟨A,n,cap,ok⟩
    have enlarge (w : Cuts.Plan) : ∃ R : Mask, R.card = k ∧
        (w ∈ A → Covering.roster (atLabel w) ⊆ R) := by
      by_cases mw : w ∈ A
      · obtain ⟨R,x,y⟩ := exists_superset_card_eq
          (show (Covering.roster (atLabel w)).card ≤ k by
            have e := cap _ mw
            have f := cost_atLabel w
            have g := Covering.roster_bound (atLabel w)
            omega)
          (show k ≤ Fintype.card L from d)
        exact ⟨R,y,fun _ => x⟩
      · obtain ⟨R,_,y⟩ := exists_subset_card_eq (s:=(univ : Mask))
          (show k ≤ (univ : Mask).card by simpa [L] using d)
        exact ⟨R,y,fun e => (mw e).elim⟩
    choose R size incl using enlarge
    refine ⟨A.image R,⟨?_,?_⟩,card_image_le.trans n⟩
    · intro r hr
      obtain ⟨w,_,rfl⟩ := mem_image.mp hr
      exact size w
    · intro s hs
      obtain ⟨w,mw,f⟩ := ok s hs.ge
      exact ⟨R w,mem_image_of_mem _ mw,(required_roster w s hs f).trans (incl w mw)⟩
  · rintro ⟨B,⟨size,hit⟩,n⟩
    refine ⟨B.image useTwice,card_image_le.trans n,?_,?_⟩
    · intro w mw
      obtain ⟨r,mr,rfl⟩ := mem_image.mp mw
      simpa [useTwice,size _ mr,two_mul] using l
    · intro live many
      obtain ⟨s,incl,sz⟩ := exists_subset_card_eq many
      obtain ⟨r,mr,sub⟩ := hit s sz
      exact ⟨useTwice r,mem_image_of_mem _ mr,serve_roster s r live sz sub incl⟩
end VolumeII.Network
