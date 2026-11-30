import SmallFiber

namespace Nightfall.TC21
open Finset
open Nightfall.AllOrder Nightfall.AllOrder.Quantum
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV12.FiberCount (Kbound primitiveFiber)
open Nightfall.TensorCharacterV21 (F2 secretSigns querySign HasDegree risk tv clip)
set_option maxHeartbeats 30000000
noncomputable section

theorem Qn_pos (K : Type*) [Fintype K] (hK : 1≤Fintype.card K) : 1≤Qn K := by
  unfold Qn
  have h : 2≤2^Fintype.card K := by
    calc
      2=2^1 := by decide
      _≤_ := Nat.pow_le_pow_right (by decide) hK
  omega

theorem Ksmall_poly (Q d : ℕ) (hd : 1≤d) :
    ∃ C : ℝ,0≤C ∧ ∀ L : ℕ,1≤L →
      (Ksmall L Q d:ℝ)≤C*(L:ℝ)^(d-1) := by
  let S := ∑ u ∈ Icc 1 d,(d*Q^(2*d-2)).choose u
  refine ⟨(52*d*S:ℕ),by positivity,?_⟩
  intro L hL
  have hLr : (1:ℝ)≤L := by exact_mod_cast hL
  have hs : (∑ j ∈ range (min L (d-1)+1),L.choose j) ≤ d*L^(d-1) := by
    calc
      _ ≤ ∑ _j ∈ range (min L (d-1)+1),L^(d-1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j≤d-1 := by have := Finset.mem_range.mp hj; omega
        calc
          _ ≤ L^j := Nat.choose_le_pow _ _
          _ ≤ _ := by exact_mod_cast (pow_le_pow_right₀ hLr hj')
      _ = (min L (d-1)+1)*L^(d-1) := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := min_le_right L (d-1); omega)
  have h : Ksmall L Q d≤(52*d*S)*L^(d-1) := by
    unfold Ksmall
    change 52*(∑ j ∈ range (min L (d-1)+1),L.choose j)*S≤_
    calc
      _ ≤ 52*(d*L^(d-1))*S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = _ := by ring
  exact_mod_cast h

def depthExponent (d : ℕ) : ℕ :=
  (if d≤4 then d-1 else 2*d-2)+2*(d-2)

theorem Ktilde_poly (Q d : ℕ) (hd : 1≤d) :
    ∃ C : ℝ,0≤C ∧ ∀ L : ℕ,1≤L →
      (Ktilde L Q d:ℝ)≤C*(L:ℝ)^(if d≤4 then d-1 else 2*d-2) := by
  by_cases h : d≤4
  · obtain ⟨C,hC,hb⟩ := Ksmall_poly Q d hd
    refine ⟨C,hC,fun L hL => ?_⟩
    simp only [Ktilde,if_pos h]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (hb L hL)
  · obtain ⟨C,hC,hb⟩ := Kbound_poly Q d hd
    refine ⟨C,hC,fun L hL => ?_⟩
    simpa [Ktilde,h] using hb L hL

theorem query_numerator_tilde_poly (Q d : ℕ) (hd : 1≤d) :
    ∃ C : ℝ,0≤C ∧ ∀ L : ℕ,1≤L →
      (Ktilde L Q d:ℝ)*(2*(d:ℝ)^2*3^(d-1)*Wt d Q L)^2≤
        C*(L:ℝ)^depthExponent d := by
  obtain ⟨Ck,hCk,hk⟩ := Ktilde_poly Q d hd
  obtain ⟨Cw,hCw,hw⟩ := Wt_poly_all Q d
  let a : ℝ := 2*(d:ℝ)^2*3^(d-1)
  have ha : 0≤a := by dsimp [a]; positivity
  refine ⟨Ck*(a*Cw)^2,by positivity,?_⟩
  intro L hL
  let e := if d≤4 then d-1 else 2*d-2
  have hW : 0≤Wt d Q L :=
    (show (0:ℝ)≤1 by norm_num).trans (Wabs_ge_one _ _ (Aop_nonneg d Q L))
  have hH : a*Wt d Q L≤(a*Cw)*(L:ℝ)^(d-2) := by
    calc
      _≤a*(Cw*(L:ℝ)^(d-2)) := mul_le_mul_of_nonneg_left (hw L hL) ha
      _=_ := by ring
  change (Ktilde L Q d:ℝ)*(a*Wt d Q L)^2≤_
  calc
    _≤(Ck*(L:ℝ)^e)*((a*Cw)*(L:ℝ)^(d-2))^2 :=
      mul_le_mul (hk L hL) (pow_le_pow_left₀ (mul_nonneg ha hW) hH 2) (sq_nonneg _) (by positivity)
    _=(Ck*(a*Cw)^2)*((L:ℝ)^e*((L:ℝ)^(d-2))^2) := by ring
    _=_ := by rw [← pow_mul,← pow_add]; congr 2 <;> simp [depthExponent,e,Nat.mul_comm]

theorem small_degree_exponents :
    depthExponent 1=0 ∧ depthExponent 2=1 ∧ depthExponent 3=4 ∧ depthExponent 4=7 := by decide

theorem quantum_depth_exponent (T : ℕ) (hT : 3≤T) :
    depthExponent (2*T)=8*T-6 := by
  unfold depthExponent
  rw [if_neg (by omega : ¬2*T≤4)]
  omega

section Main
variable {I K : Type*} [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K]
theorem nonadaptive_simulation_tilde (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K) (d : ℕ) (hd : 1 ≤ d)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Ktilde L (Qn K) d : ℝ) * (2 * (d:ℝ)^2 * 3^(d-1) * Wt d (Qn K) L)^2 / (ε^2 * δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ,
        ((univ.filter (fun s : Coord K L → F2 =>
          ε < |F (fun i => secretSigns (prefixTensor f L) s i.val) -
            ambientEval (secretSigns (prefixTensor f L) s) c|)).card : ℝ) ≤
          δ * (Fintype.card (Coord K L → F2) : ℝ) :=
  simulation_of_fiber f L hb hinj hK d hd (Ktilde L (Qn K) d) (Ktilde_pos L (Qn K) d hd (Qn_pos K hK))
    (fun z => primitive_fiber_tilde f L hb hinj hK d hd z)
    c hc hbd ε δ hε hδ


end Main

theorem quantum_simulation_tilde {I K A E : Type*}
    [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K] [Fintype A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K)
    (P : Option I → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E)
    (ψ : A → E) (w : A → ℝ) (effect : E →ₗ[ℂ] E) (T : ℕ) (hT : 1 ≤ T)
    (hP : ∀ x a b, a ≠ b → inner ℂ (P a x) (P b x) = 0)
    (hsum : ∀ x, ∑ a, P a x = x)
    (hU : ∀ k x, ‖U k x‖ ≤ ‖x‖)
    (hψ : ∀ j, ‖ψ j‖ ≤ 1) (hE : ∀ x, ‖effect x‖ ≤ ‖x‖)
    (hpos : ∀ x, 0 ≤ (inner ℂ x (effect x)).re)
    (hw : ∀ j, 0 ≤ w j) (hm : ∑ j, w j = 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Ktilde L (Qn K) (2*T):ℝ)*(2*((2*T:ℕ):ℝ)^2*3^(2*T-1)*Wt (2*T) (Qn K) L)^2/(ε^2*δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ, (∀ y, 0 ≤ F y ∧ F y ≤ 1) ∧
      ((univ.filter (fun s : Coord K L → F2 =>
        ε < |F (fun i => secretSigns (prefixTensor f L) s i.val) -
          ensembleAccept P U ψ w effect T (secretSigns (prefixTensor f L) s)|)).card : ℝ) ≤
        δ*(Fintype.card (Coord K L → F2) : ℝ)  :=
  quantum_simulation_of_fiber f L hb hinj hK P U ψ w effect T hT
    hP hsum hU hψ hE hpos hw hm (Ktilde L (Qn K) (2*T))
    (Ktilde_pos _ _ _ (by omega) (Qn_pos K hK))
    (fun z => primitive_fiber_tilde f L hb hinj hK (2*T) (by omega) z)
    ε δ hε hδ


theorem tensor_loss_transfer_tilde {I K : Type*} [Fintype I] [LinearOrder I]
    [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K) (d : ℕ) (hd : 1 ≤ d)
    (c : Coeff I) (hc : Degree c d)
    (hbd : ∀ x, 0 ≤ ambientEval x c ∧ ambientEval x c ≤ 1)
    (nu : (I → Bool) → ℝ) (hnu : ∀ x, 0 ≤ nu x) (hnmass : ∑ x, nu x = 1)
    (r D D0 : ℝ) (hr : 0 < r)
    (hdisc : ∀ h : (I → Bool) → ℝ, HasDegree h (2*d) →
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      |(∑ x, nu x*h x)-(∑ x, tensorLaw (prefixTensor f L) x*h x)| ≤ D) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Ktilde L (Qn K) d:ℝ)*(2*(d:ℝ)^2*3^(d-1)*Wt d (Qn K) L)^2/r⌋₊ ∧
      ∃ F : (I → Bool) → ℝ,
        (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
        (∀ x y, (∀ i ∈ J, x i = y i) → F x = F y) ∧
        risk nu (fun x => ambientEval x c) F ≤ r+(1+Wt d (Qn K) L)^2*D ∧
        risk nu (fun x => ambientEval x c) F ≤ r+tv (tensorLaw (prefixTensor f L)) nu ∧
        (0 ≤ D0 → (∀ x, nu x ≤ D0*tensorLaw (prefixTensor f L) x) →
          risk nu (fun x => ambientEval x c) F ≤ D0*r)  :=
  tensor_loss_transfer_of_fiber f L hb hinj hK d hd (Ktilde L (Qn K) d)
    (Ktilde_pos _ _ _ hd (Qn_pos K hK))
    (fun z => primitive_fiber_tilde f L hb hinj hK d hd z)
    c hc hbd nu hnu hnmass r D D0 hr hdisc


end
end Nightfall.TC21
#print axioms Nightfall.TC21.nonadaptive_simulation_tilde
#print axioms Nightfall.TC21.query_numerator_tilde_poly
#print axioms Nightfall.TC21.quantum_simulation_tilde
#print axioms Nightfall.TC21.tensor_loss_transfer_tilde
