import GSPNonlinearFiber

namespace Nightfall.GSP.FixedCenter
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.Relabel Nightfall.GSP.AffineInformation
open scoped BigOperators
noncomputable section

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable {X : I→Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

abbrev Extended (C : Type) (X : I→Type) : Option I→Type
  | none => C
  | some i => X i

instance (i : Option I) : Fintype (Extended C X i) := by cases i <;> infer_instance
instance (i : Option I) : DecidableEq (Extended C X i) := by cases i <;> infer_instance

def join (c : C) (x : Plant X) : Plant (Extended C X)
  | none => c
  | some i => x i

def drop (x : Plant (Extended C X)) : Plant X := fun i=>x (some i)

def extEquiv : (C×Plant X) ≃ Plant (Extended C X) where
  toFun x := join x.1 x.2
  invFun x := (x none,drop x)
  left_inv := by intro x; rfl
  right_inv := by intro x; funext i; cases i <;> rfl

/-- Exact mass of a fixed center adjoined to the original collection
of independently owned blocks. The product owner count is preserved. -/
def attach (c : C) (q : Plant X→ℝ) (x : Plant (Extended C X)) : ℝ :=
  if x none=c then q (drop x) else 0

theorem attach_sum (c : C) (q : Plant X→ℝ) :
    (∑ x,attach c q x)=∑ x,q x := by
  classical
  rw [←Equiv.sum_comp (extEquiv (C:=C) (X:=X)) (attach c q),Fintype.sum_prod_type]
  change (∑ a : C, ∑ b : Plant X, if a=c then q b else 0)=_
  rw [Finset.sum_comm]
  simp

theorem attach_entropy (c : C) (q : Plant X→ℝ) :
    entropy (attach c q)=entropy q := by
  classical
  unfold entropy
  rw [←Equiv.sum_comp (extEquiv (C:=C) (X:=X))
    (fun x=>Real.negMulLog (attach c q x)),Fintype.sum_prod_type]
  change (∑ a : C, ∑ b : Plant X, Real.negMulLog (if a=c then q b else 0))=_
  simp_rw [apply_ite Real.negMulLog,Real.negMulLog_zero]
  rw [Finset.sum_comm]
  simp

theorem drop_attach (c : C) (q : Plant X→ℝ) :
    sliceMass drop (attach c q)=q := by
  classical
  funext y
  unfold sliceMass
  rw [←Equiv.sum_comp (extEquiv (C:=C) (X:=X))
    (fun x=>if drop x=y then attach c q x else 0),Fintype.sum_prod_type]
  change (∑ a : C, ∑ b : Plant X, if b=y then (if a=c then q b else 0) else 0)=_
  rw [Finset.sum_comm]
  simp

theorem attach_product (c : C) (q : Plant X→ℝ) (hq : ProductLaw q) :
    ProductLaw (attach c q) := by
  classical
  obtain ⟨p,hp,ht,rfl⟩ := hq
  let p' : (i : Option I)→Extended C X i→ℝ
    | none,a => if a=c then 1 else 0
    | some i,a => p i a
  refine ⟨p',?_,?_,?_⟩
  · intro i a
    cases i with
    | none => simp [p']; split_ifs <;> norm_num
    | some i => exact hp i a
  · intro i
    cases i with
    | none => simp [p']
    | some i => exact ht i
  · funext x
    unfold attach prodMass
    rw [Fintype.prod_option]
    change (if x none=c then ∏ i,p i (x (some i)) else 0)=
      (if x none=c then 1 else 0)*∏ i,p i (x (some i))
    split_ifs <;> simp

theorem drop_product (q : Plant (Extended C X)→ℝ) (hq : ProductLaw q) :
    ProductLaw (sliceMass drop q) := by
  classical
  obtain ⟨p,hp,ht,rfl⟩ := hq
  let r : (i : I)→X i→ℝ := fun i=>p (some i)
  refine ⟨r,fun i=>hp (some i),fun i=>ht (some i),?_⟩
  funext y
  unfold sliceMass
  rw [←Equiv.sum_comp (extEquiv (C:=C) (X:=X))
    (fun x=>if drop x=y then prodMass p x else 0),Fintype.sum_prod_type]
  have he (c : C) (x : Plant X) : prodMass p (join c x)=p none c*prodMass r x := by
    unfold prodMass
    rw [Fintype.prod_option]
    rfl
  change (∑ a : C, ∑ b : Plant X, if b=y then prodMass p (join a b) else 0)=_
  simp only [he]
  simp
  rw [←Finset.sum_mul]
  have hnone : (∑ a : C,p none a)=1 := ht none
  rw [hnone,one_mul]

theorem attach_mixture {T : Type} [Fintype T] (c : C) (w : T→ℝ)
    (Q : T→Plant X→ℝ) :
    mixture w (fun t=>attach c (Q t))=attach c (mixture w Q) := by
  funext x
  unfold attach mixture
  by_cases h : x none=c <;> simp [h]

/-- Adjoining a deterministically fixed local register leaves the
genuine finite-generator Wyner infimum unchanged. This is not an
assumption that an optimal finite generator exists. -/
theorem fixed_center_wyner (c : C) (q : Plant X→ℝ) (hq : ∀ x,0≤q x)
    (ht : ∑ x,q x=1) : wyner (attach c q)=wyner q := by
  classical
  have ha (x : Plant (Extended C X)) : 0≤attach c q x := by
    unfold attach
    split_ifs <;> simp [hq]
  have hat : ∑ x,attach c q x=1 := by rw [attach_sum,ht]
  apply le_antisymm
  · unfold wyner
    apply le_csInf
    · obtain ⟨G,hG⟩ := point_generator q hq ht
      exact ⟨G.cost,G,rfl⟩
    · rintro v ⟨G,rfl⟩
      let H : Generator ProductLaw (attach c q) :=
        { n:=G.n
          w:=G.w
          Q:=fun t=>attach c (G.Q t)
          w_nonneg:=G.w_nonneg
          w_total:=G.w_total
          Q_nonneg:=fun t x=>by unfold attach; split_ifs <;> simp [G.Q_nonneg]
          Q_total:=fun t=>by rw [attach_sum,G.Q_total]
          Q_allowed:=fun t=>attach_product c _ (G.Q_allowed t)
          output:=by rw [attach_mixture,G.output] }
      have he : H.cost=G.cost := by
        unfold Generator.cost generatorInfo
        change entropy (mixture G.w (fun t=>attach c (G.Q t)))-_ = _
        rw [attach_mixture,attach_entropy]
        change entropy (mixture G.w G.Q) - (∑ t,G.w t * entropy (attach c (G.Q t))) = _
        simp only [attach_entropy]
      rw [←he]
      apply csInf_le
      · exact ⟨0,by rintro a ⟨T,rfl⟩; exact generator_nonnegative _ T⟩
      · exact ⟨H,rfl⟩
  · unfold wyner
    apply le_csInf
    · obtain ⟨G,hG⟩ := point_generator (attach c q) ha hat
      exact ⟨G.cost,G,rfl⟩
    · rintro v ⟨G,rfl⟩
      let H : Generator ProductLaw q :=
        { n:=G.n
          w:=G.w
          Q:=fun t=>sliceMass drop (G.Q t)
          w_nonneg:=G.w_nonneg
          w_total:=G.w_total
          Q_nonneg:=fun t=>slice_nonneg _ _ (G.Q_nonneg t)
          Q_total:=fun t=>(slice_mass_total _ _).trans (G.Q_total t)
          Q_allowed:=fun t=>drop_product _ (G.Q_allowed t)
          output:=by rw [←push_mixture,G.output,drop_attach] }
      have h : H.cost≤G.cost :=
        generator_data_processing drop G.w G.Q G.w_nonneg G.w_total G.Q_nonneg G.Q_total
      apply le_trans _ h
      apply csInf_le
      · exact ⟨0,by rintro a ⟨T,rfl⟩; exact generator_nonnegative _ T⟩
      · exact ⟨H,rfl⟩

variable {Y : Type} [Fintype Y] [DecidableEq Y]

def combinedLaw (p : C→ℝ) (q : Plant X→ℝ) (x : Plant (Extended C X)) : ℝ :=
  p (x none)*q (drop x)

def combinedLabel (f : Plant X→Y) (x : Plant (Extended C X)) : C×Y :=
  (x none,f (drop x))

theorem combined_label_mass (p : C→ℝ) (q : Plant X→ℝ) (f : Plant X→Y)
    (c : C) (y : Y) :
    sliceMass (combinedLabel f) (combinedLaw p q) (c,y)=p c*sliceMass f q y := by
  classical
  unfold sliceMass
  rw [←Equiv.sum_comp (extEquiv (C:=C) (X:=X))
    (fun x=>if combinedLabel f x=(c,y) then combinedLaw p q x else 0),
    Fintype.sum_prod_type]
  change (∑ a : C, ∑ b : Plant X, if (a,f b)=(c,y) then p a*q b else 0)=_
  simp only [Prod.mk.injEq]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x=y
  · simp [h]
  · simp [h]

theorem combined_conditional (p : C→ℝ) (q : Plant X→ℝ) (f : Plant X→Y)
    (c : C) (y : Y) (hc : p c≠0) :
    conditionalMass (combinedLabel f) (combinedLaw p q) (c,y)=
      attach c (conditionalMass f q y) := by
  classical
  funext x
  unfold conditionalMass attach
  rw [combined_label_mass]
  change (if (x none,f (drop x))=(c,y) then p (x none)*q (drop x) else 0)/
    (p c*sliceMass f q y) = (if x none=c then (if f (drop x)=y then q (drop x) else 0)/sliceMass f q y else 0)
  by_cases h : x none=c
  · rw [h]
    by_cases hy : f (drop x)=y
    · simp only [hy,Prod.mk.injEq,true_and,if_true]
      by_cases hz : sliceMass f q y=0
      · simp [hz]
      · field_simp [hc,hz]
    · simp [hy]
  · simp [h]

/-- Conditioning on the original independent center, as well as the
predictive label of the remaining blocks, preserves their exact
conditional Wyner objective and actual conditional entropy. -/
theorem independent_center_removed (p : C→ℝ) (q : Plant X→ℝ)
    (hp : ∀ c,0<p c) (hp1 : ∑ c,p c=1)
    (hq : ∀ x,0≤q x) (f : Plant X→Y) :
    conditionalWyner (combinedLabel f) (combinedLaw p q)=conditionalWyner f q ∧
    (∑ z,sliceMass (combinedLabel f) (combinedLaw p q) z *
      entropy (conditionalMass (combinedLabel f) (combinedLaw p q) z))=
      ∑ y,sliceMass f q y*entropy (conditionalMass f q y) := by
  classical
  constructor
  · unfold conditionalWyner
    rw [Fintype.sum_prod_type]
    have he (c : C) (y : Y) :
        sliceMass (combinedLabel f) (combinedLaw p q) (c,y)*
          wyner (conditionalMass (combinedLabel f) (combinedLaw p q) (c,y))=
        p c*(sliceMass f q y*wyner (conditionalMass f q y)) := by
      rw [combined_label_mass,combined_conditional _ _ _ _ _ (hp c).ne']
      by_cases hz : sliceMass f q y=0
      · simp [hz]
      · rw [fixed_center_wyner _ _ (conditional_nonneg _ _ hq _) (conditional_total _ _ _ hz)]
        ring
    simp_rw [he,←Finset.mul_sum]
    rw [←Finset.sum_mul,hp1,one_mul]
  · rw [Fintype.sum_prod_type]
    simp_rw [combined_label_mass,combined_conditional _ _ _ _ _ (hp _).ne',attach_entropy,mul_assoc,
      ←Finset.mul_sum]
    rw [←Finset.sum_mul,hp1,one_mul]

end
end Nightfall.GSP.FixedCenter

namespace Nightfall.GSP.NonlinearFiber
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation
open Nightfall.GSP.FixedCenter Nightfall.GSP.Fano
open scoped BigOperators
noncomputable section

/-- Both exact values for the full three-owner original law, including
the independent center and its presence in the centralized label.
The remaining blocks are the actual microscopic vector and selector. -/
theorem full_nonlinear_information_73 (n : ℕ) (hn : 0<n) :
    let V := Fin n→ZMod 2
    let p := combinedLaw (uniform V) (source V)
    let y := combinedLabel (C:=V) (output (V:=V))
    let s := (2:ℝ)⁻¹^n
    conditionalWyner y p/Real.log 2=binaryEntropy s/(2*Real.log 2) ∧
    (∑ k,sliceMass y p k*entropy (conditionalMass y p k))/Real.log 2=
      (n:ℝ)/2+((1+s)/2)*(binaryEntropy (s/(1+s))/Real.log 2) := by
  classical
  dsimp only
  let V := Fin n→ZMod 2
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := independent_center_removed (uniform V) (source V)
    (fun _=>by unfold uniform; positivity) (uniform_total V) source_nonneg (output (V:=V))
  rw [h.1,h.2,nonlinear_pair_wyner_73,nonlinear_pair_conditional_entropy_73]
  have hc : Fintype.card V=2^n := by simp [V]
  have hs : s V=(2:ℝ)⁻¹^n := by unfold s; rw [hc,Nat.cast_pow,inv_pow]; norm_num
  rw [hs,hc,Nat.cast_pow,Real.log_pow]
  have hl : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  constructor <;> field_simp [hl] <;> ring

end
end Nightfall.GSP.NonlinearFiber
