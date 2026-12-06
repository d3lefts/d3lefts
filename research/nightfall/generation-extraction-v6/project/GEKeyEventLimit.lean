import GEKeySmoothLimit
import GEKeyBornEvent

namespace Nightfall.GEv6.FullRank
open Matrix Filter Finset
open scoped MatrixOrder ComplexOrder Kronecker Topology
noncomputable section
variable {I J : Type*} {K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Fintype K] [DecidableEq K]

def rawEventLeft (q : K × K → ℝ) (S : Finset K) : ℝ :=
  eventCell q S true true + eventCell q S true false

def rawEventRight (q : K × K → ℝ) (S : Finset K) : ℝ :=
  eventCell q S true true + eventCell q S false true

def RawEventCap (q : K × K → ℝ) (S : Finset K) (m : ℝ) : Prop :=
  let p := rawEventLeft q S
  let r := rawEventRight q S
  eventCell q S true true - p*r ≤ m * Real.sqrt (p*(1-p)*(r*(1-r)))

theorem raw_event_cap_iff (q : K × K → ℝ) (S : Finset K) (m : ℝ)
    (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1) :
    RawEventCap q S m ↔
      let T := keyEventOfLaw q hq ht S
      T.covariance ≤ m * Real.sqrt (T.left*(1-T.left)*(T.right*(1-T.right))) := Iff.rfl

theorem raw_event_mono_cap (q : K × K → ℝ) (S : Finset K) {m m' : ℝ}
    (h : RawEventCap q S m) (hm : m ≤ m') : RawEventCap q S m' :=
  h.trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))

theorem limit_raw_event_cap (ρ σ : Sq (I × J)) (n : ℕ)
    (E : K → Sq (Fin n → I)) (F : K → Sq (Fin n → J)) (S : Finset K) (m : ℝ)
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 →
      RawEventCap (bornKeyLaw (tensorCopies (stateMix ρ σ t) n) E F) S m) :
    RawEventCap (bornKeyLaw (tensorCopies ρ n) E F) S m := by
  let q := fun t : ℝ => bornKeyLaw (tensorCopies (stateMix ρ σ t) n) E F
  let tt := fun t : ℝ => eventCell (q t) S true true
  let l := fun t : ℝ => rawEventLeft (q t) S
  let r := fun t : ℝ => rawEventRight (q t) S
  have hc (a b : Bool) : Continuous (fun t : ℝ => eventCell (q t) S a b) := by
    simp only [q, born_event_cell_eq]
    have h := (continuous_tensor_copy_born_moment n
      (binaryKeyEffect E S a) (binaryKeyEffect F S b)).comp (continuous_state_mix ρ σ)
    exact Complex.continuous_re.comp h
  have hleft : Continuous l := (hc true true).add (hc true false)
  have hright : Continuous r := (hc true true).add (hc false true)
  have hcL : Continuous (fun t : ℝ => tt t - l t*r t) :=
    (hc true true).sub (hleft.mul hright)
  have hcR : Continuous (fun t : ℝ =>
      m * Real.sqrt (l t*(1-l t)*(r t*(1-r t)))) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      ((hleft.mul (continuous_const.sub hleft)).mul (hright.mul (continuous_const.sub hright))))
  let L := 𝓝[Set.Ioi (0:ℝ)] (0:ℝ)
  haveI : L.NeBot := nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
  have hp : ∀ᶠ t : ℝ in L, 0 < t := self_mem_nhdsWithin
  have hn : ∀ᶠ t : ℝ in L, t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hle : ∀ᶠ t : ℝ in L, tt t - l t*r t ≤
      m * Real.sqrt (l t*(1-l t)*(r t*(1-r t))) :=
    (hp.and hn).mono (fun t h => hs t h.1 h.2.le)
  have h := le_of_tendsto_of_tendsto
    ((hcL.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds)
    ((hcR.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds) hle
  simpa only [tt,l,r,q,zero_state_mix,RawEventCap] using h

end
end Nightfall.GEv6.FullRank
