import GSPManuscriptExampleStatements

namespace Nightfall.GSP.Manuscript
open Nightfall.GSP.Examples
open scoped BigOperators

/-- A surjective predictive statistic whose fibers are refined by the
encoder gives an alphabet lower bound without a surjectivity assumption
on the competing encoder. -/
theorem predictive_statistic_card {S L T : Type} [Fintype L] [Fintype T]
    (label : S → L) (e : S → T) (hs : Function.Surjective label)
    (h : ∀ s t,e s=e t → label s=label t) :
    Fintype.card L≤Fintype.card T := by
  classical
  let rep : L → S := fun l => Classical.choose (hs l)
  have hr : ∀ l,label (rep l)=l := fun l=>Classical.choose_spec (hs l)
  apply Fintype.card_le_of_injective (fun l=>e (rep l))
  intro u v he
  simpa only [hr] using h (rep u) (rep v) he

theorem alphabet_product_lower {J : Type} [Fintype J] {Z : J → Type}
    [∀ j,Fintype (Z j)] (m : ℕ) (h : ∀ j,m≤Fintype.card (Z j)) :
    m^Fintype.card J≤∏ j,Fintype.card (Z j) := by
  classical
  calc
    m^Fintype.card J = ∏ _j : J,m := by simp
    _ ≤ _ := Finset.prod_le_prod' (fun j _=>h j)

theorem star_strong_injective {J V C : Type} [Fintype J] [DecidableEq J]
    [AddCommGroup V] {Z : J → Type} (ec : V → C) (ea : (j : J) → V → Z j)
    (h : StarStrong ec ea) : Function.Injective ec ∧ ∀ j,Function.Injective (ea j) := by
  refine ⟨h.1,?_⟩
  intro j u v he
  let a : J→V := fun l=>if l=j then u else 0
  let b : J→V := fun l=>if l=j then v else 0
  have hab : ∀ l,ea l (a l)=ea l (b l) := by
    intro l
    by_cases hl : l=j
    · subst l; simpa [a,b] using he
    · simp [a,b,hl]
  have hh := h.1 ((h.2 ⟨0,a⟩ ⟨0,b⟩ rfl hab).1)
  simpa [starStep,a,b] using hh

theorem star_minima_51 : StarMinima51 := by
  classical
  intro k n hk hke hn
  dsimp only
  let V := Fin n → ZMod 2
  let J := Fin k
  have hV : Fintype.card V=2^n := by simp [V,Fintype.card_fun]
  have hchar : ∀ v : V,v+v=0 := by
    intro v
    funext i
    change v i+v i=0
    have h : ∀ a : ZMod 2,a+a=0 := by intro a; fin_cases a <;> rfl
    exact h _
  have heven : ∀ v : V,Fintype.card J • v=0 := by
    intro v
    obtain ⟨m,hm⟩ := hke
    change Fintype.card (Fin k) • v=0
    rw [Fintype.card_fin,hm,add_nsmul]
    exact hchar _
  have hf : ∀ s : StarState J V,starStep (starStep (starStep (starStep s)))=s :=
    star_four heven hchar
  have hb : Function.Bijective (starStep : StarState J V→StarState J V) := by
    let g := fun s : StarState J V=>starStep (starStep (starStep s))
    have hl : Function.LeftInverse g starStep := hf
    have hr : Function.RightInverse g starStep := hf
    exact ⟨hl.injective,hr.surjective⟩
  have hs : Function.Surjective (starLabel : StarState J V→V×V) := by
    intro p
    let j0 : J := ⟨0,by omega⟩
    refine ⟨⟨p.1,fun j=>if j=j0 then p.2 else 0⟩,?_⟩
    apply Prod.ext <;> simp [starLabel]
  have hcard : Fintype.card (V×V)=2^(2*n) := by
    rw [Fintype.card_prod,hV,show 2*n=n+n by omega,pow_add]
  have ht : 2^((k+1)*n)=2^n*(2^n)^k := by
    rw [show (k+1)*n=n+n*k by ring,pow_add,pow_mul]
  refine ⟨hf,hb,hs,star_predictive_iff heven,?_,?_,?_,?_,?_,hcard,?_⟩
  · intro T _ e pred hp
    rw [←hcard]
    apply predictive_statistic_card starLabel e hs
    intro s t he
    apply (star_predictive_iff heven s t).mp
    intro r
    rw [←hp s r,←hp t r,he]
  · intro s r
    exact (congrArg Prod.fst (iter_factor starStep cancelLabelStep starLabel
      (starLabel_commutes heven) s r)).symm
  · intro C _ Z _ ec ea pred hp
    obtain ⟨hc,ha⟩ := star_weak_necessary ec ea pred hp
    have hc' : 2^n≤Fintype.card C := hV ▸ Fintype.card_le_of_injective ec hc
    have ha' : ∀ j,2^n≤Fintype.card (Z j) := fun j=>hV ▸ Fintype.card_le_of_injective (ea j) (ha j)
    refine ⟨hc',ha',?_⟩
    have hp' := alphabet_product_lower (2^n) ha'
    rw [Fintype.card_fin] at hp'
    rw [ht]
    exact Nat.mul_le_mul hc' hp'
  · intro C _ Z _ ec ea h
    obtain ⟨hc,ha⟩ := star_strong_injective ec ea h
    have hc' : 2^n≤Fintype.card C := hV ▸ Fintype.card_le_of_injective ec hc
    have ha' : ∀ j,2^n≤Fintype.card (Z j) := fun j=>hV ▸ Fintype.card_le_of_injective (ea j) (ha j)
    have hp' := alphabet_product_lower (2^n) ha'
    rw [Fintype.card_fin] at hp'
    rw [ht]
    exact Nat.mul_le_mul hc' hp'
  · constructor
    · exact fun _ _ h=>h
    · intro s t hc ha
      have he : s=t := by
        apply StarState.ext
        · exact hc
        · exact funext ha
      subst t
      exact ⟨rfl,fun _=>rfl⟩
  · change Fintype.card V * Fintype.card (J→V)=_
    rw [hV,Fintype.card_fun,hV,Fintype.card_fin,ht]

theorem cancel_minima_52 : CancelMinima52 := by
  classical
  intro K _ _ k n hk hn
  dsimp only
  let V := Fin n→K
  let J := Fin k
  let q := Fintype.card K
  have hV : Fintype.card V=q^n := by simp [V,q,Fintype.card_fun]
  have hs : Function.Surjective (cancelLabel : CancelState J V→V×V) := by
    intro p
    exact ⟨⟨p.1,p.2,0,fun _=>0⟩,by simp [cancelLabel]⟩
  have hcard : Fintype.card (V×V)=q^(2*n) := by
    rw [Fintype.card_prod,hV,show 2*n=n+n by omega,pow_add]
  have hcard3 : Fintype.card (V×V×V)=q^(3*n) := by
    rw [Fintype.card_prod,Fintype.card_prod,hV,show 3*n=n+(n+n) by omega,pow_add,pow_add]
  have ht : q^((k+3)*n)=q^(3*n)*(q^n)^k := by
    rw [show (k+3)*n=3*n+n*k by ring,pow_add,pow_mul q n k]
  refine ⟨cancel_bijective,hs,cancel_predictive_iff,?_,?_,?_,cancelWeak_exact,?_,?_,hcard,hcard3,?_⟩
  · intro T _ e pred hp
    rw [←hcard]
    apply predictive_statistic_card cancelLabel e hs
    intro s t he
    apply (cancel_predictive_iff s t).mp
    intro r
    rw [←hp s r,←hp t r,he]
  · intro s r
    exact (congrArg Prod.fst (iter_factor cancelStep cancelLabelStep cancelLabel
      cancelLabel_commutes s r)).symm
  · intro C A B _ _ _ Z _ ec ea eb ex pred hp
    obtain ⟨hc,ha,hb⟩ := cancel_weak_necessary ec ea eb ex pred hp
    have hc' : q^n≤Fintype.card C := hV ▸ Fintype.card_le_of_injective ec hc
    have ha' : q^n≤Fintype.card A := hV ▸ Fintype.card_le_of_injective ea ha
    have hb' : q^n≤Fintype.card B := hV ▸ Fintype.card_le_of_injective eb hb
    refine ⟨hc',ha',hb',?_⟩
    have hp' := alphabet_product_lower 1 (fun j => Fintype.card_pos_iff.mpr ⟨ex j 0⟩ |> Nat.succ_le_of_lt)
    have hpow : q^(3*n)=q^n*q^n*q^n := by
      rw [show 3*n=n+n+n by omega,pow_add,pow_add]
    rw [hpow,←mul_one (q^n*q^n*q^n)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc' ha') hb') (by simpa using hp')
  · intro C A B _ _ _ Z _ ec ea eb ex h
    obtain ⟨hc,ha,hb,hx⟩ := cancel_strong_injective ec ea eb ex h
    have hc' : q^n≤Fintype.card C := hV ▸ Fintype.card_le_of_injective ec hc
    have ha' : q^n≤Fintype.card A := hV ▸ Fintype.card_le_of_injective ea ha
    have hb' : q^n≤Fintype.card B := hV ▸ Fintype.card_le_of_injective eb hb
    have hx' : ∀ j,q^n≤Fintype.card (Z j) := fun j=>hV ▸ Fintype.card_le_of_injective (ex j) (hx j)
    refine ⟨hc',ha',hb',hx',?_⟩
    have hp' := alphabet_product_lower (q^n) hx'
    rw [Fintype.card_fin] at hp'
    have hpow : q^(3*n)=q^n*q^n*q^n := by
      rw [show 3*n=n+n+n by omega,pow_add,pow_add]
    rw [ht,hpow]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc' ha') hb') hp'
  · constructor
    · exact fun _ _ h=>h
    · intro s t hc ha hb hx
      have he : s=t := by
        apply CancelState.ext
        · exact hc
        · exact ha
        · exact hb
        · exact funext hx
      subst t
      exact ⟨rfl,rfl,rfl,fun _=>rfl⟩
  · change Fintype.card (V×V×V)*Fintype.card (J→V)=_
    rw [hcard3,Fintype.card_fun,hV,Fintype.card_fin,ht]

end Nightfall.GSP.Manuscript
