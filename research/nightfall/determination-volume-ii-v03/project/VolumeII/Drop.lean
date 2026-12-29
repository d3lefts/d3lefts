import VolumeII.RecordRank
/-! Omitting a single trit from an injective record either preserves
injectivity or reduces its image size by exactly a factor of three. -/
noncomputable section
namespace VolumeII.Arrival
open Plant Deadline Finset
open scoped Classical
variable {h : Pattern} {m : ℕ}

theorem additive_K (h : Pattern) (x y : Input) (q : ℕ) :
    K h (x+y) q = K h x q + K h y q := by
  have a (j : J) (t : ℕ) :
      homogeneous h (x+y) j t = homogeneous h x j t + homogeneous h y j t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [homogeneous,homogeneous,homogeneous,ih]
      change _ + ((x j).2+(y j).2) = _
      split <;> abel
  unfold K sumTo
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold impulse
  split <;> simp [a]

theorem translate_K (h : Pattern) (v x y : Input) (q : ℕ) :
    K h (v+x-y) q = K h v q + K h x q - K h y q := by
  apply eq_sub_iff_add_eq.mpr
  rw [←additive_K,sub_add_cancel,additive_K]

theorem input_size : Fintype.card Input = 3^156 := by
  simp only [Input,Branch,Trit,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  rfl

theorem full_card (full : lossless h m) (hm : 78 ≤ m) :
    Fintype.card (Output h m) = 3^235 := by
  have inj : Function.Injective (Set.rangeFactorization (tailK h m)) := by
    intro x y e
    apply (reduction h m hm).mp full
    intro q a
    exact congrFun (congrArg Subtype.val e) ⟨q,a⟩
  let f : Input ≃ Tail h m :=
    Equiv.ofBijective (Set.rangeFactorization (tailK h m)) ⟨inj,Set.rangeFactorization_surjective⟩
  have card : Fintype.card (Tail h m) = 3^156 :=
    (Fintype.card_congr f).symm.trans input_size
  exact (rank_identity h m hm).trans ((congrArg (fun a : ℕ => 3^79*a) card).trans (by rfl))

def splitTail (h : Pattern) (m : ℕ) (v : Input) : Tail h m × T :=
  (Set.rangeFactorization (tailK h m) v, K h v m)

theorem split_inj (full : lossless h (m+1)) (hm : 78 ≤ m) :
    Function.Injective (splitTail h m) := by
  intro x y e
  apply (reduction h _ (by omega)).mp full
  intro q hq
  obtain ⟨lo,hi⟩ := mem_Ico.mp hq
  by_cases a : q = m
  · subst q; exact congrArg Prod.snd e
  · have eq : tailK h m x = tailK h m y := congrArg (fun p => p.1.val) e
    exact congrFun eq ⟨q,mem_Ico.mpr ⟨lo,by omega⟩⟩

theorem split_onto (full : lossless h (m+1)) (hm : 78 ≤ m) (miss : ¬ lossless h m) :
    Function.Surjective (splitTail h m) := by
  rw [reduction _ _ hm,reduced] at miss
  push Not at miss
  obtain ⟨x,y,agree,ne⟩ := miss
  have diff : K h x m ≠ K h y m := by
    intro e
    apply ne
    apply split_inj full hm
    exact Prod.ext (Subtype.ext (funext (fun i => agree i i.property))) e
  rintro ⟨⟨_,⟨v,rfl⟩⟩,w⟩
  have f (u : Input) (a : ∀ q ∈ Ico 78 m, K h u q = K h v q) (b : K h u m = w) :
      splitTail h m u = (⟨tailK h m v,⟨v,rfl⟩⟩,w) :=
    Prod.ext (Subtype.ext (funext (fun i => a i i.property))) b
  have trit : ∀ c d a b : T, a ≠ b → c = d ∨ c+a-b = d ∨ c+b-a = d := by decide
  rcases trit (K h v m) w _ _ diff with same|pos|neg
  · exact ⟨v,f v (by intros;rfl) same⟩
  · exact ⟨v+x-y,f _ (fun q mq => by rw [translate_K,agree q mq,add_sub_cancel_right])
      (by rw [translate_K,pos])⟩
  · exact ⟨v+y-x,f _ (fun q mq => by rw [translate_K,agree q mq,add_sub_cancel_right])
      (by rw [translate_K,neg])⟩

theorem drop_card (full : lossless h (m+1)) (hm : 78 ≤ m) (miss : ¬ lossless h m) :
    Fintype.card (Output h m) = 3^234 := by
  let f : Input ≃ Tail h m × T :=
    Equiv.ofBijective (splitTail h m) ⟨split_inj full hm,split_onto full hm miss⟩
  have reduce (x : ℕ) (h : 3^156 = x * 3) : x = 3^155 :=
    Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) (h.symm.trans (by rfl))
  have c : Fintype.card T = 3 := ZMod.card _
  have e : Fintype.card (Tail h m) = 3^155 :=
    reduce _ (input_size.symm.trans ((Fintype.card_congr f).trans
      ((Fintype.card_prod _ _).trans (congrArg (fun x => Fintype.card (Tail h m)*x) c))))
  exact (rank_identity h m hm).trans ((congrArg (fun a : ℕ => 3^79*a) e).trans (by rfl))

end VolumeII.Arrival
