import GSPNoisy
import GSPExamples
import GSPAffineInformation

namespace Nightfall.GSP.NoisyHistory
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.Noisy

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
abbrev V (n : ℕ) := Fin n → F

def pack (s : Examples.CancelState J (V n)) : Flat J n
  | (.c,k) => s.c k
  | (.a,k) => s.a k
  | (.b,k) => s.b k
  | (.x j,k) => s.x j k

def unpack (s : Flat J n) : Examples.CancelState J (V n) :=
  ⟨localRegister s .c,localRegister s .a,localRegister s .b,fun j => localRegister s (.x j)⟩

def stateEquiv : Flat J n ≃ Examples.CancelState J (V n) where
  toFun := unpack
  invFun := pack
  left_inv s := by
    funext t
    rcases t with ⟨i,k⟩
    cases i <;> rfl
  right_inv s := by cases s; rfl

theorem unpack_cancel (s : Flat J n) :
    unpack (cancel s) = Examples.cancelStep (unpack s) := by
  ext <;> simp [unpack,localRegister,cancel,Examples.cancelStep,Finset.sum_apply]

theorem flat_cancel_bijective :
    Function.Bijective (cancel : Flat J n → Flat J n) := by
  have h : (cancel : Flat J n → Flat J n) =
      stateEquiv.symm ∘ Examples.cancelStep ∘ stateEquiv := by
    funext s
    apply stateEquiv.injective
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    exact unpack_cancel s
  rw [h]
  exact stateEquiv.symm.bijective.comp
    (Examples.cancel_bijective.comp stateEquiv.bijective)

def noiseMass (η : ℝ) : Flat J n → ℝ :=
  prodMass (fun _ => bitMass η 0)

theorem noiseMass_total (η : ℝ) :
    ∑ ξ : Flat J n,noiseMass η ξ=1 := by
  unfold noiseMass
  rw [prodMass_sum]
  simp [bitMass_total]

theorem noiseMass_nonneg (η : ℝ) (h0 : 0≤η) (h1 : η≤1) (ξ : Flat J n) :
    0≤noiseMass η ξ := by
  unfold noiseMass prodMass
  apply Finset.prod_nonneg
  intro i _
  change 0≤(if ξ i=0 then 1-η else η)
  split_ifs <;> linarith

theorem noisyLaw_translate (η : ℝ) (s y : Flat J n) :
    noisyLaw η s y = noiseMass η (y-cancel s) := by
  unfold noisyLaw noiseMass prodMass
  apply Finset.prod_congr rfl
  intro i _
  simp [bitMass,Pi.sub_apply,sub_eq_zero]

/-- All states communicate in one tick under the literal independent
positive Bernoulli output noise of the manuscript. -/
theorem noisy_full_support (η : ℝ) (hη : 0<η) (hη' : η<1/2)
    (s y : Flat J n) : 0<noisyLaw η s y := by
  unfold noisyLaw prodMass
  apply Finset.prod_pos
  intro i _
  change 0 < (if y i=cancel s i then 1-η else η)
  split_ifs <;> linarith

theorem noisy_column_total (η : ℝ) (y : Flat J n) :
    ∑ s,noisyLaw η s y=1 := by
  classical
  let e := Equiv.ofBijective (cancel : Flat J n → Flat J n) flat_cancel_bijective
  let f : Flat J n ≃ Flat J n :=
    {toFun := fun s => y-e s
     invFun := fun x => e.symm (y-x)
     left_inv := by intro s; simp
     right_inv := by intro x; simp}
  simp_rw [noisyLaw_translate]
  change (∑ s,noiseMass η (f s))=1
  rw [Equiv.sum_comp f (noiseMass η),noiseMass_total]

theorem noisy_uniform_invariant (η : ℝ) (y : Flat J n) :
    (∑ s,AffineInformation.uniform (Flat J n) s*noisyLaw η s y)=
      AffineInformation.uniform (Flat J n) y := by
  unfold AffineInformation.uniform
  rw [←Finset.mul_sum,noisy_column_total,mul_one]

def center (s : Flat J n) : V n := localRegister s .c

def central (s : Flat J n) : V n × V n :=
  (center s,localRegister s .a+localRegister s .b)

def weak (s : Flat J n) : V n × V n × V n :=
  (center s,localRegister s .a,localRegister s .b)

def shift (s ξ : Flat J n) : Flat J n := cancel s+ξ

def centralUpdate (p : V n × V n) (ξ : Flat J n) : V n × V n :=
  (p.1+p.2+localRegister ξ .c,
   p.2+localRegister ξ .a+localRegister ξ .b)

def weakUpdate (p : V n × V n × V n) (ξ : Flat J n) : V n × V n × V n :=
  (p.1+p.2.1+p.2.2+localRegister ξ .c,
   p.2.1+localRegister ξ .a,p.2.2+localRegister ξ .b)

def weakCentral (p : V n × V n × V n) : V n × V n :=
  (p.1,p.2.1+p.2.2)

theorem central_shift (s ξ : Flat J n) :
    central (shift s ξ)=centralUpdate (central s) ξ := by
  apply Prod.ext <;> funext k <;>
    simp [central,center,shift,centralUpdate,localRegister,cancel] <;> abel

theorem weakCentral_update (p : V n × V n × V n) (ξ : Flat J n) :
    weakCentral (weakUpdate p ξ)=centralUpdate (weakCentral p) ξ := by
  apply Prod.ext <;> simp [weakCentral,weakUpdate,centralUpdate] <;> abel

theorem noise_shift_push (η : ℝ) (s : Flat J n) :
    sliceMass (shift s) (noiseMass η)=noisyLaw η s := by
  classical
  funext y
  rw [noisyLaw_translate]
  unfold sliceMass
  rw [Finset.sum_eq_single (y-cancel s)]
  · simp [shift,add_comm]
  · intro ξ _ hne
    have h : shift s ξ≠y := by
      intro h'
      apply hne
      unfold shift at h'
      calc
        ξ = (cancel s+ξ)-cancel s := by abel
        _ = _ := by rw [h']
    simp [h]
  · simp

noncomputable def centralKernel (η : ℝ) :
    Unit → (V n × V n) → (V n × V n) → ℝ :=
  fun _ p => sliceMass (centralUpdate (J:=J) p) (noiseMass η)

noncomputable def weakKernel (η : ℝ) :
    Unit → (V n × V n × V n) → (V n × V n × V n) → ℝ :=
  fun _ p => sliceMass (weakUpdate (J:=J) p) (noiseMass η)

theorem central_kernel_push (η : ℝ) (s : Flat J n) :
    sliceMass central (noisyLaw η s)=centralKernel (J:=J) η () (central s) := by
  classical
  rw [←noise_shift_push,slice_composition]
  change sliceMass (fun ξ => central (shift s ξ)) (noiseMass η)=_
  simp_rw [central_shift]
  rfl

theorem weak_central_push (η : ℝ) (p : V n × V n × V n) :
    sliceMass weakCentral (weakKernel (J:=J) η () p)=
      centralKernel (J:=J) η () (weakCentral p) := by
  classical
  unfold weakKernel centralKernel
  rw [slice_composition]
  change sliceMass (fun ξ => weakCentral (weakUpdate p ξ)) (noiseMass η)=_
  simp_rw [weakCentral_update]

/-- Any exact Markov factor preserves every finite record word, not
only one-time marginals. -/
theorem factor_words {X Z O A : Type} [Fintype X] [Fintype Z]
    [DecidableEq Z] [DecidableEq O]
    (K : A → X → X → ℝ) (L : A → Z → Z → ℝ)
    (e : X → Z) (o : X → O) (r : Z → O)
    (ho : ∀ x,r (e x)=o x)
    (hpush : ∀ a x,sliceMass e (K a x)=L a (e x)) :
    ∀ w final x,wordLaw K o w final x=wordLaw L r w final (e x) := by
  classical
  intro w
  induction w with
  | nil => intro final x; simp [wordLaw,ho]
  | cons a w ih =>
    rcases a with ⟨y,b⟩
    intro final x
    simp only [wordLaw,ho]
    split_ifs
    · simp_rw [ih final]
      rw [←ProductKernel.push_expectation e (K b x)
        (fun z => wordLaw L r w final z),hpush]
    · rfl

theorem central_words (η : ℝ) (s : Flat J n) (w : List (V n × Unit)) (final : V n) :
    wordLaw (fun _ => noisyLaw η) center w final s =
      wordLaw (centralKernel (J:=J) η) Prod.fst w final (central s) := by
  exact factor_words _ _ central center Prod.fst (fun _ => rfl)
    (fun _ x => central_kernel_push η x) w final s

theorem weak_words (η : ℝ) (s : Flat J n) (w : List (V n × Unit)) (final : V n) :
    wordLaw (fun _ => noisyLaw η) center w final s =
      wordLaw (weakKernel (J:=J) η) Prod.fst w final (weak s) := by
  rw [central_words η s w final]
  exact (factor_words _ _ weakCentral Prod.fst Prod.fst (fun _ => rfl)
    (fun _ p => weak_central_push (J:=J) η p) w final (weak s)).symm

theorem central_surjective : Function.Surjective (central : Flat J n → V n × V n) := by
  intro p
  refine ⟨pack ⟨p.1,p.2,0,fun _ => 0⟩,?_⟩
  apply Prod.ext <;> funext k <;> simp [central,center,localRegister,pack]

theorem record_law_iff (η : ℝ) (hη : η<1/2) (s t : Flat J n) :
    (∀ w final,wordLaw (fun (_ : Unit) => noisyLaw η) center w final s =
      wordLaw (fun (_ : Unit) => noisyLaw η) center w final t) ↔
      central s=central t := by
  classical
  constructor
  · intro h
    have hc : center s=center t := by
      have he := h [] (center s)
      simp only [wordLaw,if_pos rfl] at he
      by_contra hn
      simp [Ne.symm hn] at he
    have hn : sliceMass center (noisyLaw η s) =
        sliceMass center (noisyLaw η t) := by
      funext y
      have he := h [(center s,())] y
      simp only [wordLaw,if_pos rfl,←hc] at he
      unfold sliceMass
      simpa only [mul_ite,mul_one,mul_zero,if_true] using he
    have hb (k : Fin n) : cancel s (.c,k)=cancel t (.c,k) := by
      have he := congrArg (sliceMass (fun v : V n => v k)) hn
      rw [slice_composition,slice_composition] at he
      have hs : sliceMass ((fun v : V n => v k) ∘ center) (noisyLaw η s) 1 =
          eventMass (noisyLaw η s) (fun y => y (.c,k)=1) := by
        unfold sliceMass eventMass
        apply Finset.sum_congr rfl
        intro y hy
        by_cases h : y (.c,k)=1 <;> simp [Function.comp_def,center,localRegister,h]
      have ht : sliceMass ((fun v : V n => v k) ∘ center) (noisyLaw η t) 1 =
          eventMass (noisyLaw η t) (fun y => y (.c,k)=1) := by
        unfold sliceMass eventMass
        apply Finset.sum_congr rfl
        intro y hy
        by_cases h : y (.c,k)=1 <;> simp [Function.comp_def,center,localRegister,h]
      have he' := congrFun he 1
      rw [hs,ht,noisy_bit_marginal,noisy_bit_marginal] at he'
      rcases Activation.bit_zero_or_one (cancel s (.c,k)) with h0|h0 <;>
        rcases Activation.bit_zero_or_one (cancel t (.c,k)) with h1|h1 <;>
        rw [h0,h1] at he' ⊢ <;> first | rfl | (simp [bitMass] at he'; linarith)
    apply Prod.ext
    · exact hc
    · funext k
      have he := hb k
      have hck := congrFun hc k
      change s (.c,k)=t (.c,k) at hck
      change s (.c,k)+s (.a,k)+s (.b,k)=t (.c,k)+t (.a,k)+t (.b,k) at he
      rw [hck,add_assoc,add_assoc] at he
      exact add_left_cancel he
  · intro h w final
    rw [central_words η s,central_words η t,h]

end Nightfall.GSP.NoisyHistory
