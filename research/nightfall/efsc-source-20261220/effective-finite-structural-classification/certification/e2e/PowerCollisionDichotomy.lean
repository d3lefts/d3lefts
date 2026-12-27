import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

namespace Nightfall.PoweredClosure

variable {X Y : Type*}

/-- Any bounded-period collision family with a multiplicative powering action
    has an all-positive-exponents or eventual-coprime dichotomy. -/
theorem collision_dichotomy
    (F : X → Y) (act : ℕ → X → X) (N q : ℕ) (hq : 0 < q)
    (hact : ∀ a b x, act a (act b x) = act (a * b) x)
    (hinj : ∀ n, 0 < n → n.Coprime q → Function.Injective (act n))
    (hbad : ∀ n, 0 < n → ¬ n.Coprime q → ∃ x y, x ≠ y ∧ act n x = act n y)
    (hperiod : ∀ n m, N ≤ n → N ≤ m → n % q = m % q →
      ∀ x y, F (act n x) = F (act n y) ↔ F (act m x) = F (act m y)) :
    (∀ n, 0 < n → ∃ x y, x ≠ y ∧ F (act n x) = F (act n y)) ∨
    (∀ n, 0 < n → N ≤ n → (Function.Injective (F ∘ act n) ↔ n.Coprime q)) := by
  classical
  by_cases early : ∃ k, N ≤ k ∧ k.Coprime q ∧
      ∃ x y, x ≠ y ∧ F (act k x) = F (act k y)
  · left
    obtain ⟨k,hk,hkc,x,y,hxy,hF⟩ := early
    intro m hm
    by_cases hc : m.Coprime q
    · let c := Nat.chineseRemainder hc 0 k
      let n := (c : ℕ) + (N+1) * (m*q)
      have hn : N ≤ n := by
        have hpos : 1 ≤ m*q := Nat.mul_pos hm hq
        calc
          N ≤ (N+1)*1 := by simp
          _ ≤ (N+1)*(m*q) := Nat.mul_le_mul_left _ hpos
          _ ≤ n := Nat.le_add_left _ _
      have hnm : n ≡ (0:ℕ) [MOD m] := by
        have hh : (N+1) * (m*q) ≡ 0 [MOD m] := by
          change _ % m = 0 % m
          rw [Nat.zero_mod]
          apply Nat.mod_eq_zero_of_dvd
          refine ⟨(N+1)*q, ?_⟩
          ac_rfl
        simpa [n] using c.property.1.add hh
      have hnq : n ≡ k [MOD q] := by
        have hh : (N+1) * (m*q) ≡ 0 [MOD q] := by
          change _ % q = 0 % q
          rw [Nat.zero_mod]
          apply Nat.mod_eq_zero_of_dvd
          refine ⟨(N+1)*m, ?_⟩
          ac_rfl
        simpa [n] using c.property.2.add hh
      have h0 := (hperiod k n hk hn hnq.symm x y).mp hF
      obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero (show n % m = 0 by simpa [Nat.ModEq] using hnm)
      have hncp : n.Coprime q := by
        change n.gcd q = 1
        calc
          n.gcd q = (n % q).gcd q := by rw [Nat.gcd_comm n q, Nat.gcd_rec q n]
          _ = (k % q).gcd q := by rw [show n % q = k % q from hnq]
          _ = k.gcd q := by rw [Nat.gcd_comm k q, Nat.gcd_rec q k]
          _ = 1 := hkc
      refine ⟨act s x, act s y, ?_, ?_⟩
      · intro he
        apply hxy (hinj n (by dsimp [n]; positivity) hncp ?_)
        rw [hs, ← hact, ← hact, he]
      · rwa [hact, hact, ← hs]
    · obtain ⟨u,v,huv,h⟩ := hbad m hm hc
      exact ⟨u,v,huv,congrArg F h⟩
  · right
    intro n hn hN
    constructor
    · intro h
      by_contra hco
      obtain ⟨x,y,hxy,he⟩ := hbad n hn hco
      exact hxy (h (congrArg F he))
    · intro hc x y he
      by_contra hne
      exact early ⟨n,hN,hc,x,y,hne,he⟩

end Nightfall.PoweredClosure

namespace Nightfall.PoweredClosure

variable {K D Y : Type*} [Field K]

theorem field_pow_injective_of_coprime (q n : ℕ) (hn : 0 < n) (hc : n.Coprime q)
    (hq : ∀ a : K, IsOfFinOrder a → a^q = 1) :
    Function.Injective (fun a : K => a ^ n) := by
  intro a b hab
  change a^n = b^n at hab
  by_cases hb : b = 0
  · subst b
    simpa [zero_pow hn.ne', pow_eq_zero_iff hn.ne'] using hab
  · have hratio : (a/b)^n = 1 := by
      rw [div_pow, hab, div_self (pow_ne_zero _ hb)]
    have hq' := hq (a/b) (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hratio⟩)
    have horder : orderOf (a/b) = 1 :=
      Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one hratio) (orderOf_dvd_of_pow_eq_one hq')
    have h := orderOf_eq_one_iff.mp horder
    exact (div_eq_iff hb).mp h |>.trans (one_mul b)

theorem nontrivial_root_from_non_coprime (q n : ℕ) (hq : 0 < q) (hn : 0 < n)
    (hgen : ∃ ζ : K, orderOf ζ = q) (hc : ¬ n.Coprime q) :
    ∃ a : K, a ≠ 1 ∧ a^n = 1 := by
  obtain ⟨ζ,hζ⟩ := hgen
  let d := n.gcd q
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hdn : d ∣ n := Nat.gcd_dvd_left _ _
  have hd₀ : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hd₁ : d ≠ 1 := hc
  have he : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd₀
  have hfact : q/d*d = q := Nat.div_mul_cancel hdq
  have hpow : orderOf (ζ^(q/d)) = d := by
    rw [orderOf_pow' _ he.ne',hζ,Nat.gcd_eq_right]
    · exact Nat.div_eq_of_eq_mul_left he (by rw [Nat.mul_comm d]; exact hfact.symm)
    · exact ⟨d,hfact.symm⟩
  refine ⟨ζ^(q/d),?_,?_⟩
  · intro h
    apply hd₁
    simpa [h] using hpow.symm
  · apply orderOf_dvd_iff_pow_eq_one.mp
    rwa [hpow]

theorem coordinate_power_collision_dichotomy [Nonempty D]
    (F : (D → K) → Y) (N q : ℕ) (hq : 0 < q)
    (hqkill : ∀ a : K, IsOfFinOrder a → a^q = 1)
    (hgen : ∃ ζ : K, orderOf ζ = q)
    (hperiod : ∀ n m, N ≤ n → N ≤ m → n % q = m % q →
      ∀ x y : D → K,
      F (fun i => x i ^ n) = F (fun i => y i ^ n) ↔
        F (fun i => x i ^ m) = F (fun i => y i ^ m)) :
    (∀ n, 0 < n → ∃ x y : D → K, x ≠ y ∧
      F (fun i => x i ^ n) = F (fun i => y i ^ n)) ∨
    (∀ n, 0 < n → N ≤ n →
      (Function.Injective (fun x : D → K => F (fun i => x i ^ n)) ↔ n.Coprime q)) := by
  apply collision_dichotomy F (fun n x i => x i ^ n) N q hq
  · intro a b x
    funext i
    rw [← pow_mul, Nat.mul_comm]
  · intro n hn hc x y hxy
    funext i
    exact field_pow_injective_of_coprime q n hn hc hqkill (congrFun hxy i)
  · intro n hn hc
    obtain ⟨a,ha,han⟩ := nontrivial_root_from_non_coprime q n hq hn hgen hc
    inhabit D
    exact ⟨(fun _ : D => a),(fun _ : D => 1),
      (fun he => ha (congrFun he default)), funext (fun _ => han.trans (one_pow _).symm)⟩
  · exact hperiod

#print axioms collision_dichotomy
#print axioms coordinate_power_collision_dichotomy
end Nightfall.PoweredClosure

namespace Nightfall.PoweredClosure

variable {K D J : Type*} [Field K] [NumberField K]
open scoped NumberField

theorem numberField_exists_order_torsion (K : Type*) [Field K] [NumberField K] :
    ∃ ζ : K, orderOf ζ = NumberField.Units.torsionOrder K := by
  obtain ⟨z,hz⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := NumberField.Units.torsion K)).mp inferInstance
  let f : NumberField.Units.torsion K →* K :=
    (algebraMap (𝓞 K) K).toMonoidHom.comp
      ((Units.coeHom (𝓞 K)).comp (NumberField.Units.torsion K).subtype)
  have hinj : Function.Injective f :=
    NumberField.RingOfIntegers.coe_injective.comp (Units.val_injective.comp Subtype.coe_injective)
  exact ⟨f z,(orderOf_injective f hinj z).trans hz⟩

theorem numberField_torsion_annihilates (w : K) (h : IsOfFinOrder w) :
    w ^ NumberField.Units.torsionOrder K = 1 := by
  have hp : 0 < orderOf w := orderOf_pos_iff.mpr h
  letI : NeZero (orderOf w) := ⟨hp.ne'⟩
  obtain ⟨d, hd⟩ := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
    (IsPrimitiveRoot.orderOf w)
  rw [hd, pow_mul, (IsPrimitiveRoot.orderOf w).pow_eq_one, one_pow]

noncomputable def polynomialCollisionSystem (P : J → MvPolynomial D K) (j : J) :
    MvPolynomial (D ⊕ D) K :=
  MvPolynomial.rename Sum.inl (P j) - MvPolynomial.rename Sum.inr (P j)

theorem eval_polynomialCollisionSystem_iff (P : J → MvPolynomial D K) (x y : D → K) :
    (∀ j, MvPolynomial.eval (Sum.elim x y) (polynomialCollisionSystem P j) = 0) ↔
      (fun j => MvPolynomial.eval x (P j)) = (fun j => MvPolynomial.eval y (P j)) := by
  rw [funext_iff]
  simp [polynomialCollisionSystem, MvPolynomial.eval_rename, Function.comp_def, sub_eq_zero]

theorem numberField_polynomial_collision_dichotomy [Nonempty D]
    (P : J → MvPolynomial D K) (N : ℕ)
    (hperiod : ∀ n m, N ≤ n → N ≤ m →
      n % NumberField.Units.torsionOrder K = m % NumberField.Units.torsionOrder K →
      ∀ z : D ⊕ D → K,
      (∀ j, MvPolynomial.eval (fun i => z i ^ n) (polynomialCollisionSystem P j) = 0) ↔
        (∀ j, MvPolynomial.eval (fun i => z i ^ m) (polynomialCollisionSystem P j) = 0)) :
    let F : (D → K) → J → K := fun x j => MvPolynomial.eval x (P j)
    let q := NumberField.Units.torsionOrder K
    (∀ n, 0 < n → ∃ x y : D → K, x ≠ y ∧
      F (fun i => x i ^ n) = F (fun i => y i ^ n)) ∨
    (∀ n, 0 < n → N ≤ n →
      (Function.Injective (fun x : D → K => F (fun i => x i ^ n)) ↔ n.Coprime q)) := by
  dsimp only
  refine coordinate_power_collision_dichotomy (fun x j => MvPolynomial.eval x (P j)) N (NumberField.Units.torsionOrder K)
    (NumberField.Units.torsionOrder_pos K) numberField_torsion_annihilates
    (numberField_exists_order_torsion K) ?_
  intro n m hn hm hmod x y
  rw [← eval_polynomialCollisionSystem_iff, ← eval_polynomialCollisionSystem_iff]
  have eqPow (a : ℕ) : (fun i => Sum.elim x y i ^ a) =
      Sum.elim (fun i => x i ^ a) (fun i => y i ^ a) := by
    funext i
    cases i <;> rfl
  simpa only [eqPow] using hperiod n m hn hm hmod (Sum.elim x y)

#print axioms numberField_polynomial_collision_dichotomy
end Nightfall.PoweredClosure
