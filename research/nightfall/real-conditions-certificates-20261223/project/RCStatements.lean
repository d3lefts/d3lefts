import RCQuantumModels
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # The certified statements

One proposition per result; `RCMain.lean` proves each of them. This file imports definitions only
from `RCDefs`, `RCModels`, `RCQuantumModels` and the developments they build on.

Conventions: a code is an injective linear map `Φ : K^σ → K^ι`, a possibility space is a proper
subspace `W` of `K^σ`, `certIdeal Φ W r` is `J_r(W)`, `idealOf W` is `I(W)`, `dRel` is the relative
distance and `tau` the certificate threshold. -/

open scoped TensorProduct RealInnerProductSpace
open MvPolynomial Nightfall.Composition Nightfall.GBC Nightfall.DistanceSaturation
  Nightfall.SpanWeight

set_option linter.deprecated false

namespace Nightfall.RealCond

/-- **2.4.** The relative distance is unchanged by extension of scalars. -/
def claimScalarExtension : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (σ ι : Type) [Fintype σ] [DecidableEq σ]
    [Fintype ι] [DecidableEq ι] (Φ : (σ → F) →ₗ[F] (ι → F)) (W : Submodule F (σ → F)),
    dRel (extCode K Φ) (extSpace K W) = dRel Φ W

/-- **3.1(a).** The ideal of `Y` restricts to the ideal of `Φ⁻¹(Y)`; the intersection over the
edit supports is the ideal of `N_r = Φ⁻¹(Z_r)`; and `N_r = W` iff `r ≤ d_rel`. -/
def claimReduction : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] (Φ : (σ → K) →ₗ[K] (ι → K)), Function.Injective Φ →
    (∀ Y : Submodule K (ι → K),
      Ideal.map (aeval (coordForm Φ)) (idealOf Y) = idealOf (Y.comap Φ)) ∧
    ∀ W : Submodule K (σ → K), W ≠ ⊤ →
      (∀ r, restrictedInter Φ W r =
        Recoverability.vanishingIdeal (Φ ⁻¹' editSet (wordSpace Φ W) r)) ∧
      ∀ r, 1 ≤ r → (Φ ⁻¹' editSet (wordSpace Φ W) r = (W : Set (σ → K)) ↔ r ≤ dRel Φ W)

/-- **3.2(1).** Above the relative distance, `J_r(W) ≠ I(W)^r`. -/
def claimCollision : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Infinite K] (σ ι : Type) [Fintype σ] [DecidableEq σ]
    [Fintype ι] [DecidableEq ι] (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)), W ≠ ⊤ →
    ∀ r, dRel Φ W < r → certIdeal Φ W r ≠ idealOf W ^ r

/-- **3.2(2), the exact sequence.** For `1 ≤ r ≤ d_rel` the restricted intersection `N` is `I(W)`,
and the inclusions `J_r(W) ≤ I(W)^r ≤ N` give `0 → I(W)^r/J_r(W) → N/J_r(W) → N/I(W)^r → 0`. -/
def claimDefectSequence : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Infinite K] (σ ι : Type) [Fintype σ] [DecidableEq σ]
    [Fintype ι] [DecidableEq ι] (Φ : (σ → K) →ₗ[K] (ι → K)), Function.Injective Φ →
    ∀ W : Submodule K (σ → K), W ≠ ⊤ → ∀ r, 1 ≤ r → r ≤ dRel Φ W →
      restrictedInter Φ W r = idealOf W ∧
      ∃ (hJ : certIdeal Φ W r ≤ idealOf W ^ r) (hP : idealOf W ^ r ≤ restrictedInter Φ W r),
        let J := certIdeal Φ W r
        let P := idealOf W ^ r
        let N := restrictedInter Φ W r
        let a : (P ⧸ J.submoduleOf P) →ₗ[MvPolynomial σ K] (N ⧸ J.submoduleOf N) :=
          Submodule.mapQ _ _ (Submodule.inclusion hP) fun _ hx => hx
        let b : (N ⧸ J.submoduleOf N) →ₗ[MvPolynomial σ K] (N ⧸ P.submoduleOf N) :=
          Submodule.mapQ _ _ LinearMap.id fun _ hx => hJ hx
        Function.Injective a ∧ Function.Exact a b ∧ Function.Surjective b

/-- **3.2(3), over any infinite field and at every order.** A linear map from the degree-`r` part
of `I(W)^r` onto the dual of the common moments of `D` and `Z'_r`, with kernel the degree-`r` part
of `J_r(W)`. It evaluates `f` against a signed law. -/
def claimDuality : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Infinite K] (σ ι : Type) [Fintype σ] [DecidableEq σ]
    [Fintype ι] [DecidableEq ι] (Φ : (σ → K) →ₗ[K] (ι → K)), Function.Injective Φ →
    ∀ (W : Submodule K (σ → K)) (r : ℕ),
      ∃ P : RCPP.topPart (idealOf W ^ r) r →ₗ[K] Module.Dual K (commonMoments Φ W r),
        Function.Surjective P ∧
        (∀ f, P f = 0 ↔ (f : MvPolynomial σ K) ∈ RCPP.topPart (certIdeal Φ W r) r) ∧
        ∀ (f : RCPP.topPart (idealOf W ^ r) r) (n : ℕ) (a : Fin n → K) (x : Fin n → σ → K)
          (ht : ∑ j, a j • tpow K r (redMap Φ W (x j)) ∈ commonMoments Φ W r),
          P f ⟨_, ht⟩ = ∑ j, a j * eval (x j) (f : MvPolynomial σ K)

/-- **3.4.** If `(r+1)!` is invertible, saturation at order `r + 1` gives saturation at `r`. -/
def claimMonotone : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Infinite K] (σ ι : Type) [Fintype σ] [DecidableEq σ]
    [Fintype ι] [DecidableEq ι] (Φ : (σ → K) →ₗ[K] (ι → K)), Function.Injective Φ →
    ∀ (W : Submodule K (σ → K)) (r : ℕ), ((r + 1).factorial : K) ≠ 0 →
      certIdeal Φ W (r + 1) = idealOf W ^ (r + 1) → certIdeal Φ W r = idealOf W ^ r

/-- **3.5.** In characteristic zero `τ` is the largest `r ≤ d_rel` with `O_r = 0`, and `τ = d_rel`
iff `O_{d_rel} = 0`. -/
def claimThreshold : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (σ ι : Type) [Fintype σ] [DecidableEq σ]
    [Fintype ι] [DecidableEq ι] (Φ : (σ → K) →ₗ[K] (ι → K)), Function.Injective Φ →
    ∀ W : Submodule K (σ → K), W ≠ ⊤ →
      IsGreatest {r | r ≤ dRel Φ W ∧ codeDefect Φ W r = ⊥} (tau Φ W) ∧
      (tau Φ W = dRel Φ W ↔ codeDefect Φ W (dRel Φ W) = ⊥)

/-- **3.7.** Over every infinite field and for every `q ≥ 1`, vectors `δ` in general position
exist, and each gives an injective code with `d_rel = q` and `τ = 1`. In characteristic zero its
defect spaces are nonzero at every order from 2 on. -/
def claimGap : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Infinite K] (q : ℕ), 1 ≤ q →
    (∃ δ : Fin q → K, Generic δ) ∧
    ∀ δ : Fin q → K, Generic δ →
      Function.Injective (gapCode δ) ∧ gapSpace K q ≠ ⊤ ∧ dRel (gapCode δ) (gapSpace K q) = q ∧
      tau (gapCode δ) (gapSpace K q) = 1 ∧
      (CharZero K → ∀ r, 2 ≤ r → codeDefect (gapCode δ) (gapSpace K q) r ≠ ⊥)

/-- **4.1.** When `r!` is invertible, `O_r` is the space of common `r`-th moments of signed laws
on `D` and on `Z'_r`; and over any infinite field `J_r(W) = I(W)^r` iff there is no nonzero common
moment. -/
def claimMoments : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (σ ι : Type) [Fintype σ] [DecidableEq σ]
    [Fintype ι] [DecidableEq ι] (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) (r : ℕ),
    ((r.factorial : K) ≠ 0 → codeDefect Φ W r = commonMoments Φ W r) ∧
    (∀ (Y : Set (QuotSpace Φ W)) (t : ⨂[K] _ : Fin r, QuotSpace Φ W), t ∈ moments r Y ↔
      ∃ (n : ℕ) (a : Fin n → K) (x : Fin n → QuotSpace Φ W), (∀ j, x j ∈ Y) ∧
        t = ∑ j, a j • tpow K r (x j)) ∧
    (Infinite K → Function.Injective Φ →
      (certIdeal Φ W r = idealOf W ^ r ↔ commonMoments Φ W r = ⊥))

/-- **4.2, distance bound.** If a signed law on `D` and a positive law agree up to `ε` in the
`2m`-th moment along each vector of an orthonormal basis of `D^⊥`, then the positive law has
`∑ b_l dist(z_l, D)^{2m} ≤ c^m ε` with `c = dim D^⊥`. -/
def claimDistanceBound : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (κ α β : Type) [Fintype κ] [Fintype α] [Fintype β] (D : Submodule ℝ V)
    (ψ : OrthonormalBasis κ ℝ Dᗮ) (m : ℕ), 1 ≤ m →
    ∀ (a : α → ℝ) (x : α → V), (∀ j, x j ∈ D) →
    ∀ (b : β → ℝ), (∀ l, 0 ≤ b l) → ∀ (z : β → V) (ε : ℝ),
      (∀ k, |∑ l, b l * ⟪(ψ k : V), z l⟫ ^ (2 * m) -
        ∑ j, a j * ⟪(ψ k : V), x j⟫ ^ (2 * m)| ≤ ε) →
      ∑ l, b l * Metric.infDist (z l) (D : Set V) ^ (2 * m) ≤ (Fintype.card κ : ℝ) ^ m * ε

/-- **4.3(a).** At odd order every element of `O_r` is the common `r`-th moment of a probability
law on `D` and one on `Z'_r`. -/
def claimOddRealized : Prop :=
  ∀ (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (Φ : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (W : Submodule ℝ (σ → ℝ)) (r : ℕ), Odd r →
    ∀ t ∈ codeDefect Φ W r, IsLawMoment r (codeQuot Φ W : Set (QuotSpace Φ W)) t ∧
      IsLawMoment r (localSet ℝ (siteVec Φ W) r) t

/-- **4.5.** Marginals on at most `k` qubits miss the coset coherence of every state on the code
space iff `k < d_rel(W)`; and `τ(W_K) ≤ d_rel(W)`, with equality iff no order up to `d_rel(W)` has
a defect. -/
def claimBlindness : Prop :=
  ∀ (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)), Function.Injective Φ →
    ∀ W : Submodule (ZMod 2) (σ → ZMod 2), W ≠ ⊤ →
      (∀ k : ℕ, (∀ M : Op ι, density M → codeSupported (binCode Φ : Set (Word ι)) M →
        ∀ A : Finset ι, A.card ≤ k → marginal A (cosetDephase (W.map Φ) M) = marginal A M) ↔
        k < dRel Φ W) ∧
      ∀ (K : Type) [Field K] [DecidableEq K] [Infinite K] [Algebra (ZMod 2) K],
        tau (extCode K Φ) (extSpace K W) ≤ dRel Φ W ∧
        (tau (extCode K Φ) (extSpace K W) = dRel Φ W ↔ ∀ s ≤ dRel Φ W,
          certIdeal (extCode K Φ) (extSpace K W) s = idealOf (extSpace K W) ^ s)

/-- **4.6.** For the even-weight code of length 4 and the span of 1111, over every infinite
field, `d_rel = 2` and `τ = 1`. -/
def claimEvenCode : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [Infinite K],
    Function.Injective (evenCode K) ∧ evenSpace K ≠ ⊤ ∧
    dRel (evenCode K) (evenSpace K) = 2 ∧ tau (evenCode K) (evenSpace K) = 1

/-- **4.7.** `τ(W_K) ≤ d_rel(W) ≤ σ(C) ≤ K(ψ_ζ)` for every proper `W` and all unit phases `ζ`;
at `W = 0` the first two are the minimum distance. -/
def claimChain : Prop :=
  ∀ (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (Φ : (σ → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)), Function.Injective Φ →
    ∀ (K : Type) [Field K] [DecidableEq K] [Infinite K] [Algebra (ZMod 2) K],
      (∀ W : Submodule (ZMod 2) (σ → ZMod 2), W ≠ ⊤ →
        ∀ ζ : Word ι → ℂ, (∀ c ∈ binCode Φ, ‖ζ c‖ = 1) →
          tau (extCode K Φ) (extSpace K W) ≤ dRel Φ W ∧ dRel Φ W ≤ spanWeight (binCode Φ) ∧
          spanWeight (binCode Φ) ≤ detOrder (phaseMemory (binCode Φ) ζ)) ∧
      ((⊥ : Submodule (ZMod 2) (σ → ZMod 2)) ≠ ⊤ →
        tau (extCode K Φ) (extSpace K (⊥ : Submodule (ZMod 2) (σ → ZMod 2))) = dRel Φ ⊥ ∧
        dRel Φ ⊥ = minDist (binCode Φ))

/-- **5.2, linear part.** In characteristic zero and for `1 ≤ r ≤ d_rel`,
`(L(D) ∩ L(Z'_r)) / L(D ∩ Z'_r)` is `O_r`. -/
def claimLinearObstruction : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (σ ι : Type) [Fintype σ] [DecidableEq σ]
    [Fintype ι] [DecidableEq ι] (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) (r : ℕ),
    1 ≤ r → r ≤ dRel Φ W →
    @QuotientIs K _ (⨂[K] _ : Fin r, QuotSpace Φ W) _ _ (commonMoments Φ W r)
      (moments (K := K) r
        ((codeQuot Φ W : Set (QuotSpace Φ W)) ∩ localSet K (siteVec Φ W) r))
      (codeDefect Φ W r)

/-- **5.2, positive part, over the reals.** At even order `L(D) ∩ K(Z) = K(D ∩ Z)` and
`K(D) ∩ K(Z) = K(D ∩ Z)` for every subspace `D` and every set `Z`; at odd order `K(Z) = L(Z)` for
every symmetric set. -/
def claimPositiveObstruction : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Z : Set V),
    (∀ (D : Submodule ℝ V) (m : ℕ), 1 ≤ m →
      (moments (K := ℝ) (2 * m) (D : Set V) : Set (⨂[ℝ] _ : Fin (2 * m), V)) ∩
          posMoments (2 * m) Z = posMoments (2 * m) ((D : Set V) ∩ Z) ∧
      posMoments (2 * m) (D : Set V) ∩ posMoments (2 * m) Z =
        posMoments (2 * m) ((D : Set V) ∩ Z)) ∧
    ∀ r : ℕ, Odd r → (∀ z ∈ Z, -z ∈ Z) →
      posMoments r Z = (moments (K := ℝ) r Z : Set (⨂[ℝ] _ : Fin r, V))

/-- **6.3.** A morphism of configurations maps `O_r` injectively into `O'_r` and nonzero collision
points to nonzero collision points, so `dim O_r ≤ dim O'_r`, `d'_rel ≤ d_rel` and `τ' ≤ τ`. -/
def claimTransport : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (σ ι σ' ι' : Type) [Fintype σ]
    [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype σ'] [DecidableEq σ'] [Fintype ι']
    [DecidableEq ι'] (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K))
    (Φ' : (σ' → K) →ₗ[K] (ι' → K)) (W' : Submodule K (σ' → K)),
    Function.Injective Φ → Function.Injective Φ' → W ≠ ⊤ → ∀ T : ConfigMorphism Φ W Φ' W',
      (∀ r, ∀ t ∈ codeDefect Φ W r, powMap r T.toMap t ∈ codeDefect Φ' W' r ∧
        (powMap r T.toMap t = 0 → t = 0)) ∧
      (∀ r, ∀ y ∈ (codeQuot Φ W : Set (QuotSpace Φ W)) ∩ localSet K (siteVec Φ W) r, y ≠ 0 →
        T.toMap y ∈ (codeQuot Φ' W' : Set (QuotSpace Φ' W')) ∩ localSet K (siteVec Φ' W') r ∧
          T.toMap y ≠ 0) ∧
      (∀ r, Module.finrank K (codeDefect Φ W r) ≤ Module.finrank K (codeDefect Φ' W' r)) ∧
      W' ≠ ⊤ ∧ dRel Φ' W' ≤ dRel Φ W ∧ tau Φ' W' ≤ tau Φ W

/-- **6.3, laws.** Moments of probability laws push forward along a linear map. -/
def claimLawTransport : Prop :=
  ∀ (V V' : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] (r : ℕ)
    (T : V →ₗ[ℝ] V') (Y : Set V) (Y' : Set V'), (∀ y ∈ Y, T y ∈ Y') →
    ∀ t : ⨂[ℝ] _ : Fin r, V, IsLawMoment r Y t → IsLawMoment r Y' (powMap r T t)

end Nightfall.RealCond
