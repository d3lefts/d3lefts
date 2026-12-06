import GSPCore

namespace Nightfall.GSP.ApproxClosure

open scoped BigOperators
abbrev F := ZMod 2
inductive Node (k : ℕ) where
  | c | a | b | x (r : Fin k)
  deriving DecidableEq
abbrev Reg (n : ℕ) := Fin n → F
abbrev State (k n : ℕ) := Node k → Reg n

/-- The actual cancellation network (equation cancel), in characteristic two. -/
def step {k n : ℕ} (s : State k n) : State k n
  | .c => s .c + s .a + s .b
  | .a => s .a + ∑ r : Fin k, s (.x r)
  | .b => s .b - ∑ r : Fin k, s (.x r)
  | .x r => s (.x r) + s .c

def bitProb (η : ℝ) (b : F) : ℝ := if b = 0 then η else 1-η

theorem binary_cases (b : F) : b = 0 ∨ b = 1 := by
  have hb := ZMod.val_lt b
  have h : b.val = 0 ∨ b.val = 1 := by omega
  rcases h with h | h
  · left
    apply ZMod.val_injective 2
    simpa [ZMod.val_zero] using h
  · right
    apply ZMod.val_injective 2
    simpa [ZMod.val_one_eq_one_mod] using h

theorem bitProb_separation (η : ℝ) (hη : η < 1/2)
    (u v : F) (h : u ≠ v) :
    |bitProb η u - bitProb η v| = 1-2*η := by
  rcases binary_cases u with hu|hu <;> rcases binary_cases v with hv|hv
  · exact False.elim (h (hu.trans hv.symm))
  · rw [hu,hv]
    simp [bitProb]
    rw [abs_of_nonpos (by linarith)]
    ring
  · rw [hu,hv]
    simp [bitProb]
    rw [abs_of_nonneg (by linarith)]
    ring
  · exact False.elim (h (hu.trans hv.symm))

def encode {k n : ℕ} {Z : Node k → Type}
    (e : (i : Node k) → Reg n → Z i) (s : State k n) : (i : Node k) → Z i :=
  fun i => e i (s i)

/-- If the bit is constant on encoder fibers, it has a total decoder.
No surjectivity assumption on the declared alphabet is needed. -/
theorem decoder_exists {n : ℕ} {Z : Type} (e : Reg n → Z) (j : Fin n)
    (h : ∀ v w, e v = e w → v j = w j) :
    ∃ d : Z → F, ∀ v, d (e v) = v j := by
  classical
  let d : Z → F := fun z =>
    if hz : ∃ v : Reg n, e v = z then hz.choose j else 0
  refine ⟨d, ?_⟩
  intro v
  have hv : ∃ w : Reg n, e w = e v := ⟨v,rfl⟩
  dsimp [d]
  rw [dif_pos hv]
  exact h hv.choose v hv.choose_spec

/-- Event form of the TV triangle argument. The hypothesis on marginals
is precisely the single-bit law of independent Bernoulli output noise
for every bit that is decodable from the encoded output. The original
and replacement laws are otherwise unrestricted. -/
theorem decoded_next_bit {k n : ℕ} {Z : Node k → Type}
    (e : (i : Node k) → Reg n → Z i)
    (p : State k n → Set ((i : Node k) → Z i) → ℝ)
    (q : ((i : Node k) → Z i) → Set ((i : Node k) → Z i) → ℝ)
    (η ε : ℝ) (hη : η < 1/2) (hε : ε < (1-2*η)/2)
    (happrox : ∀ s E, |p s E - q (encode e s) E| ≤ ε)
    (hmarg : ∀ i j (d : Z i → F), (∀ v, d (e i v) = v j) →
      ∀ s, p s {z | d (z i) = 1} = bitProb η (step s i j))
    (i : Node k) (j : Fin n)
    (hread : ∀ v w, e i v = e i w → v j = w j)
    (s t : State k n) (hst : encode e s = encode e t) :
    step s i j = step t i j := by
  obtain ⟨d,hd⟩ := decoder_exists (e i) j hread
  let E : Set ((i : Node k) → Z i) := {z | d (z i) = 1}
  have hs := happrox s E
  have ht := happrox t E
  rw [← hst] at ht
  have htriangle : |p s E - p t E| ≤ 2*ε := by
    have hh := abs_add_le (p s E - q (encode e s) E)
      (-(p t E - q (encode e s) E))
    rw [abs_neg] at hh
    have he : p s E - q (encode e s) E +
        -(p t E - q (encode e s) E) = p s E - p t E := by ring
    rw [he] at hh
    linarith
  change |p s {z | d (z i) = 1} - p t {z | d (z i) = 1}| ≤ 2*ε at htriangle
  rw [hmarg i j d hd s, hmarg i j d hd t] at htriangle
  by_contra hne
  rw [bitProb_separation η hη _ _ hne] at htriangle
  linarith

def isolated {k n : ℕ} (i : Node k) (v : Reg n) : State k n :=
  fun j => if j = i then v else 0

theorem isolated_encode_eq {k n : ℕ} {Z : Node k → Type}
    (e : (i : Node k) → Reg n → Z i) (i : Node k)
    (v w : Reg n) (h : e i v = e i w) :
    encode e (isolated i v) = encode e (isolated i w) := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [encode,isolated] using h
  · simp [encode,isolated,hj]

/-- Proposition 6.3 lower-bound core: exact record retention propagates
through the actual cancellation network. All local encoders are
injective even for a centralized replacement law. -/
theorem cancellation_injective {k n : ℕ} {Z : Node k → Type}
    (e : (i : Node k) → Reg n → Z i)
    (p : State k n → Set ((i : Node k) → Z i) → ℝ)
    (q : ((i : Node k) → Z i) → Set ((i : Node k) → Z i) → ℝ)
    (η ε : ℝ) (hη : η < 1/2) (hε : ε < (1-2*η)/2)
    (happrox : ∀ s E, |p s E - q (encode e s) E| ≤ ε)
    (hmarg : ∀ i j (d : Z i → F), (∀ v, d (e i v) = v j) →
      ∀ s, p s {z | d (z i) = 1} = bitProb η (step s i j))
    (hc : Function.Injective (e .c)) :
    ∀ i, Function.Injective (e i) := by
  have force := decoded_next_bit e p q η ε hη hε happrox hmarg
  have ha : Function.Injective (e .a) := by
    intro v w h
    funext j
    have h' := force .c j (fun v w h => congrFun (hc h) j)
      (isolated .a v) (isolated .a w) (isolated_encode_eq e .a v w h)
    simpa [step,isolated] using h'
  have hb : Function.Injective (e .b) := by
    intro v w h
    funext j
    have h' := force .c j (fun v w h => congrFun (hc h) j)
      (isolated .b v) (isolated .b w) (isolated_encode_eq e .b v w h)
    simpa [step,isolated] using h'
  have hx : ∀ r : Fin k, Function.Injective (e (.x r)) := by
    intro r v w h
    funext j
    have h' := force .a j (fun v w h => congrFun (ha h) j)
      (isolated (.x r) v) (isolated (.x r) w)
      (isolated_encode_eq e (.x r) v w h)
    simpa [step,isolated,Finset.sum_apply] using h'
  intro i
  cases i with
  | c => exact hc
  | a => exact ha
  | b => exact hb
  | x r => exact hx r

theorem local_cardinality {k n : ℕ} {Z : Node k → Type}
    [∀ i, Fintype (Z i)] (e : (i : Node k) → Reg n → Z i)
    (h : ∀ i, Function.Injective (e i)) :
    ∀ i, 2^n ≤ Fintype.card (Z i) := by
  intro i
  have hh := Fintype.card_le_of_injective (e i) (h i)
  simpa [Reg, Fintype.card_fun, ZMod.card] using hh


/-- The full noisy next-state pushforward, with the noise law supplied
as an event-probability function on binary noise arrays. -/
def noisyEncodedLaw {k n : ℕ} {Z : Node k → Type}
    (e : (i : Node k) → Reg n → Z i)
    (noise : Set (State k n) → ℝ)
    (s : State k n) (E : Set ((i : Node k) → Z i)) : ℝ :=
  noise {ξ | encode e (step s + ξ) ∈ E}

/-- Independence is not needed for the converse: the prescribed
Bernoulli marginal of each output-noise coordinate is enough. -/
theorem noisyEncodedLaw_marginal {k n : ℕ} {Z : Node k → Type}
    (e : (i : Node k) → Reg n → Z i)
    (noise : Set (State k n) → ℝ) (η : ℝ)
    (hzero : ∀ i j, noise {ξ | ξ i j = 0} = 1-η)
    (hone : ∀ i j, noise {ξ | ξ i j = 1} = η)
    (i : Node k) (j : Fin n) (d : Z i → F)
    (hd : ∀ v, d (e i v) = v j) (s : State k n) :
    noisyEncodedLaw e noise s {z | d (z i) = 1} =
      bitProb η (step s i j) := by
  have he : {ξ : State k n | encode e (step s + ξ) ∈ {z | d (z i) = 1}} =
      {ξ : State k n | step s i j + ξ i j = 1} := by
    ext ξ
    simp [encode,hd]
  unfold noisyEncodedLaw
  rw [he]
  rcases binary_cases (step s i j) with h|h
  · simp [h,bitProb,hone]
  · rw [h]
    have he' : {ξ : State k n | 1 + ξ i j = 1} = {ξ : State k n | ξ i j = 0} := by
      ext ξ
      simp
    rw [he',hzero]
    simp [bitProb]

/-- Author-side endpoint for the actual noisy state model and the
event formulation of uniform TV approximation. All encoder alphabets
must retain at least n bits, and all encoders must be injective. -/
theorem noisy_cancellation_bound {k n : ℕ} {Z : Node k → Type}
    [∀ i, Fintype (Z i)] (e : (i : Node k) → Reg n → Z i)
    (noise : Set (State k n) → ℝ)
    (q : ((i : Node k) → Z i) → Set ((i : Node k) → Z i) → ℝ)
    (η ε : ℝ) (hη : η < 1/2) (hε : ε < (1-2*η)/2)
    (hzero : ∀ i j, noise {ξ | ξ i j = 0} = 1-η)
    (hone : ∀ i j, noise {ξ | ξ i j = 1} = η)
    (happrox : ∀ s E, |noisyEncodedLaw e noise s E - q (encode e s) E| ≤ ε)
    (hc : Function.Injective (e .c)) :
    (∀ i, Function.Injective (e i)) ∧
    (∀ i, 2^n ≤ Fintype.card (Z i)) := by
  have h := cancellation_injective e (noisyEncodedLaw e noise) q η ε hη hε
    happrox (noisyEncodedLaw_marginal e noise η hzero hone) hc
  exact ⟨h,local_cardinality e h⟩

/-- Identity encoders and the original noisy kernel give exact
attainment, independently of whether the noise is correlated. -/
theorem identity_attainment {k n : ℕ} (noise : Set (State k n) → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ q : State k n → Set (State k n) → ℝ,
      (∀ s E, |noisyEncodedLaw (fun _ v => v) noise s E -
        q (encode (fun _ v => v) s) E| ≤ ε) ∧
      Fintype.card (Reg n) = 2^n := by
  refine ⟨noisyEncodedLaw (fun _ v => v) noise, ?_, ?_⟩
  · intro s E
    change |noisyEncodedLaw (fun _ v => v) noise s E -
      noisyEncodedLaw (fun _ v => v) noise s E| ≤ ε
    simpa using hε
  · simp [Reg,Fintype.card_fun,ZMod.card]

end Nightfall.GSP.ApproxClosure
