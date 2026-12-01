import Price

namespace Nightfall.GeometryBeforeCoherence

-- Basis labels are the binary information coordinates.
def InfoSite : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 2 × InfoSite n

instance infoFintype (n : ℕ) : Fintype (InfoSite n) := by
  induction n with
  | zero => change Fintype Unit; infer_instance
  | succ n ih =>
    change Fintype (Fin 2 × InfoSite n)
    letI := ih
    infer_instance

def codeBasis : (n : ℕ) → InfoSite n → Word n
  | 0, _ => 1
  | n+1, (i,s) => if i=0 then (codeBasis n s,zero n) else (zero n,codeBasis n s)

theorem code_basis_weight (n : ℕ) (s : InfoSite n) :
    physicalWeight n (codeBasis n s) = 2^n := by
  rw [weight_physical]
  induction n with
  | zero => norm_num [codeBasis,weight]
  | succ n ih =>
    rcases s with ⟨i,s⟩
    fin_cases i
    · change weight n (codeBasis n s)+weight n (zero n)+
        weight n (add n (codeBasis n s) (zero n))=2^(n+1)
      rw [add_zero,weight_zero,ih,pow_succ]
      omega
    · change weight n (zero n)+weight n (codeBasis n s)+
        weight n (add n (zero n) (codeBasis n s))=2^(n+1)
      rw [zero_add,weight_zero,ih,pow_succ]
      omega

-- Finite binary span, with constructors recording the exact generating set.
inductive Generated (n : ℕ) : Word n → Prop
  | origin : Generated n (zero n)
  | basis (i : InfoSite n) : Generated n (codeBasis n i)
  | plus {a b : Word n} : Generated n a → Generated n b → Generated n (add n a b)

theorem generated_left (n : ℕ) (w : Word n) (h : Generated n w) :
    Generated (n+1) (w,zero n) := by
  induction h with
  | origin => exact Generated.origin
  | basis i =>
    have h := Generated.basis (n:=n+1) (0,i)
    simpa [codeBasis] using h
  | plus h1 h2 ih1 ih2 =>
    have hh := Generated.plus ih1 ih2
    change Generated (n+1) (add n _ _,add n (zero n) (zero n)) at hh
    rw [add_zero] at hh
    exact hh

theorem generated_right (n : ℕ) (w : Word n) (h : Generated n w) :
    Generated (n+1) (zero n,w) := by
  induction h with
  | origin => exact Generated.origin
  | basis i =>
    have h := Generated.basis (n:=n+1) (1,i)
    simpa [codeBasis] using h
  | plus h1 h2 ih1 ih2 =>
    have hh := Generated.plus ih1 ih2
    change Generated (n+1) (add n (zero n) (zero n),add n _ _) at hh
    rw [add_zero] at hh
    exact hh

theorem basis_spans (n : ℕ) (w : Word n) : Generated n w := by
  induction n with
  | zero =>
    change ZMod 2 at w
    fin_cases w
    · exact Generated.origin
    · exact Generated.basis ()
  | succ n ih =>
    rcases w with ⟨a,b⟩
    have hh := Generated.plus (generated_left n a (ih a)) (generated_right n b (ih b))
    change Generated (n+1) (add n a (zero n),add n (zero n) b) at hh
    rw [add_zero,zero_add] at hh
    exact hh

-- The set of all line parity checks in the physical tensor grid.
def LineChecks (n : ℕ) (x : Site n → ZMod 2) : Prop :=
  ∀ s t u, coordinateLine n s t u → x s+x t=x u

theorem eval_line_checks (n : ℕ) (w : Word n) : LineChecks n (eval n w) := by
  intro s t u h
  have he := (row_sum_iff_line n s t u).mpr h
  have hdot : ∀ (m : ℕ) (a b c : Word m),
      dot m a (add m b c) = dot m a b+dot m a c := by
    intro m
    induction m with
    | zero => intro a b c; change a*(b+c)=a*b+a*c; ring
    | succ m ih =>
      rintro ⟨a,d⟩ ⟨b,e⟩ ⟨c,f⟩
      change dot m a (add m b c)+dot m d (add m e f)=_
      rw [ih,ih]
      change _= (dot m a b+dot m d e)+(dot m a c+dot m d f)
      ring
  rw [eval_dot_row,eval_dot_row,eval_dot_row,← he,hdot]

theorem line_checks_characterize_code (n : ℕ) (x : Site n → ZMod 2) :
    LineChecks n x ↔ ∃ w : Word n, eval n w=x := by
  constructor
  · intro h
    induction n with
    | zero =>
      refine ⟨x (),?_⟩
      funext s
      cases s
      rfl
    | succ n ih =>
      let left : Site n → ZMod 2 := fun s => x (0,s)
      let right : Site n → ZMod 2 := fun s => x (1,s)
      have hl : LineChecks n left := by
        intro s t u hs
        exact h (0,s) (0,t) (0,u) (Or.inl ⟨rfl,rfl,hs⟩)
      have hr : LineChecks n right := by
        intro s t u hs
        exact h (1,s) (1,t) (1,u) (Or.inl ⟨rfl,rfl,hs⟩)
      obtain ⟨a,ha⟩ := ih left hl
      obtain ⟨b,hb⟩ := ih right hr
      refine ⟨(a,b),?_⟩
      funext site
      rcases site with ⟨i,s⟩
      fin_cases i
      · change eval n a s = x (0,s)
        exact congrFun ha s
      · change eval n b s = x (1,s)
        exact congrFun hb s
      · change eval n (add n a b) s = x (2,s)
        rw [eval_add,congrFun ha s,congrFun hb s]
        exact h (0,s) (1,s) (2,s) (Or.inr ⟨by decide,by decide,by decide,rfl,rfl⟩)
  · rintro ⟨w,rfl⟩
    exact eval_line_checks n w

-- The binary information-set restriction of the code is an actual bijection.
def infoEmbed : (n : ℕ) → InfoSite n → Site n
  | 0, _ => ()
  | n+1, (i,s) => (Fin.castLE (by decide : 2≤3) i, infoEmbed n s)

def infoRead (n : ℕ) (w : Word n) : InfoSite n → ZMod 2 :=
  fun i => eval n w (infoEmbed n i)

def infoDecode : (n : ℕ) → (InfoSite n → ZMod 2) → Word n
  | 0, f => f ()
  | n+1, f => (infoDecode n (fun s => f (0,s)),infoDecode n (fun s => f (1,s)))

theorem info_decode_read (n : ℕ) (w : Word n) : infoDecode n (infoRead n w)=w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨a,b⟩
    change (infoDecode n (infoRead n a),infoDecode n (infoRead n b))=(a,b)
    rw [ih a,ih b]

theorem info_read_decode (n : ℕ) (f : InfoSite n → ZMod 2) :
    infoRead n (infoDecode n f)=f := by
  induction n with
  | zero => funext s; cases s; rfl
  | succ n ih =>
    funext site
    rcases site with ⟨i,s⟩
    fin_cases i
    · change infoRead n (infoDecode n (fun s => f (0,s))) s=f (0,s)
      rw [ih]
    · change infoRead n (infoDecode n (fun s => f (1,s))) s=f (1,s)
      rw [ih]

def informationEquiv (n : ℕ) : Word n ≃ (InfoSite n → ZMod 2) :=
  ⟨infoRead n,infoDecode n,info_decode_read n,info_read_decode n⟩

theorem info_card (n : ℕ) : Fintype.card (InfoSite n)=2^n := by
  induction n with
  | zero => simp [InfoSite,infoFintype]
  | succ n ih =>
    change Fintype.card (Fin 2 × InfoSite n)=2^(n+1)
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ]
    ring

theorem site_card (n : ℕ) : Fintype.card (Site n)=3^n := by
  induction n with
  | zero => simp [Site,siteFintype]
  | succ n ih =>
    change Fintype.card (Fin 3 × Site n)=3^(n+1)
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ]
    ring

theorem word_card (n : ℕ) : Fintype.card (Word n)=2^(2^n) := by
  rw [Fintype.card_congr (informationEquiv n), Fintype.card_fun,info_card]
  have h : Fintype.card (ZMod 2)=2 := by decide
  rw [h]

end Nightfall.GeometryBeforeCoherence
