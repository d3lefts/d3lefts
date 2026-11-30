import RobustTerminal
import PaperVITensorTerminal

namespace Nightfall.TC21
open Finset Real
open Nightfall.TensorCharacterV12.RobustGeometry
open Nightfall.SynthesisWynerEntropy (Recovery)
open Nightfall.Route1FiniteEntropyProjection (H)
open Nightfall.ProductSpace.Transfer (prodMass)
open Nightfall.Route1Polylog (wynerGen wynerCI wynerSet wynerCI_eq_wynerGen
  wynerSet_nonempty mutInfo_eq Hent)
set_option maxHeartbeats 40000000
noncomputable section

def listCap (M N D t b r : ℕ) : ℝ :=
  min (M:ℝ) ((2:ℝ)^((r:ℝ)*b*N/((D:ℝ)-2*t)))

theorem listCap_ge_one (M N D t b r : ℕ) (hM : 1≤M) (ht : 2*t<D) :
    1≤listCap M N D t b r := by
  unfold listCap
  apply le_min (by exact_mod_cast hM)
  apply Real.one_le_rpow (by norm_num)
  have ht' : 0<(D:ℝ)-2*t := by
    have h : ((2*t:ℕ):ℝ)<D := by exact_mod_cast ht
    push_cast at h
    linarith
  positivity

section Main
variable {I K A : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype A] [DecidableEq A] [Nonempty A]

theorem heavy_list_cap (C : Finset (I → Bool)) (D t b r : ℕ) (ht : 2*t<D)
    (L : I → Finset K) (hL : ∀ i,(L i).card≤b) :
    (min C.card (2^(r*(heavy L D t).card)) : ℝ) ≤
      listCap C.card (Fintype.card I) D t b r := by
  classical
  have hh := heavy_incidence_bound L b (D-2*t) hL
  have hd : 0<(D:ℝ)-2*t := by
    have h : ((2*t:ℕ):ℝ)<D := by exact_mod_cast ht
    push_cast at h
    linarith
  have hh' : ((D:ℝ)-2*t)*(heavy L D t).card≤(b:ℝ)*Fintype.card I := by
    have h := (show ((D-2*t:ℕ):ℝ)*(heavy L D t).card≤(b:ℝ)*Fintype.card I by exact_mod_cast hh)
    rw [Nat.cast_sub (by omega : 2*t≤D)] at h
    push_cast at h
    exact h
  have hH : ((heavy L D t).card:ℝ)≤(b:ℝ)*Fintype.card I/((D:ℝ)-2*t) := by
    apply (le_div_iff₀ hd).mpr
    simpa [mul_comm] using hh'
  have he : ((r*(heavy L D t).card:ℕ):ℝ)≤(r:ℝ)*b*Fintype.card I/((D:ℝ)-2*t) := by
    push_cast
    calc
      _ ≤ (r:ℝ)*((b:ℝ)*Fintype.card I/((D:ℝ)-2*t)) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by ring
  unfold listCap
  apply min_le_min le_rfl
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

/-- Theorem 12, robust representation obstruction, with an actual finite
conditional kernel for the original coupling and Wyner's general auxiliary
infimum. The two conclusions use the manuscript's real list-size cap.
The information is measured in bits by division by log 2. -/
theorem robust_representation_obstruction (C : Finset (I → Bool)) (hC : 2≤C.card)
    (D t b r : ℕ) (ht : 2*t<D) (hb : 1≤b) (hr : 1≤r)
    (E : (K → A) → I → Bool) (T : K → Recovery I A) (L : I → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i,z j=z' j) → E z i=E z' i)
    (hL : ∀ i,(L i).card≤b) (hdepth : ∀ j,(T j).depth≤r)
    (hD : ∀ x ∈ C,∀ y ∈ C,x≠y → D≤hd x y)
    (ν : (K → A) → ℝ) (hν : ∀ z,0≤ν z) (hν1 : ∑ z,ν z=1)
    (k : (K → A) → (I → Bool) → ℝ) (hk : ∀ z x,0≤k z x)
    (hk1 : ∀ z,∑ x,k z x=1) (hks : ∀ z x,x∉C → k z x=0)
    (hunif : ∀ x,∑ z,ν z*k z x=if x∈C then 1/(C.card:ℝ) else 0)
    (eta : ℝ) (heta : 0≤eta) (heta' : eta<1/2)
    (hs : 1-eta≤∑ z,ν z*(∑ x ∈ goodWords C E (fun x j => (T j).eval x) t z,k z x)) :
    let Λ := listCap C.card (Fintype.card I) D t b r
    max 0 ((1-2*eta)*(Real.log ((C.card:ℝ)/Λ)/Real.log 2)-1) ≤
        wynerGen ν / Real.log 2 ∧
    (∀ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → K → A → ℝ),
      (∀ j,0≤w j) → (∑ j,w j=1) → (∀ j i a,0≤p j i a) →
      (∀ j i,∑ a,p j i a=1) → (∀ z,ν z=∑ j,w j*prodMass (p j) z) →
      (1-2*eta)*(C.card:ℝ)/Λ≤n) := by
  classical
  let Λ := listCap C.card (Fintype.card I) D t b r
  let Λn : ℝ := min (C.card:ℝ) (2^(r*(heavy L D t).card):ℕ)
  have hΛ : 1≤Λ := listCap_ge_one _ _ _ _ _ _ (by omega) ht
  have hΛn : 1≤Λn := by
    apply le_min (by exact_mod_cast (show 1≤C.card by omega))
    have hn : 0<(2:ℕ)^(r*(heavy L D t).card) := by positivity
    exact_mod_cast (show 1≤(2:ℕ)^(r*(heavy L D t).card) by omega)
  have hΛle : Λn≤Λ := by
    have h := heavy_list_cap C D t b r ht L hL
    simpa [Λ,Λn,Nat.cast_min] using h
  have hlog := Real.log_le_log (by linarith : 0<Λn) hΛle
  have hpos : 0≤1-2*eta := by linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0<(C.card:ℝ) := by exact_mod_cast (show 0<C.card by omega)
  have hm (n : ℕ) (w : Fin n → ℝ) (p : Fin n → K → A → ℝ)
      (hw : ∀ j,0≤w j) (hw1 : ∑ j,w j=1) (hp : ∀ j i a,0≤p j i a)
      (hp1 : ∀ j i,∑ a,p j i a=1)
      (hmix : ∀ z,ν z=∑ j,w j*prodMass (p j) z) :
      max 0 ((1-2*eta)*(Real.log (C.card:ℝ)-Real.log Λ)-Real.log 2)≤
        H ν-∑ j,w j*H (prodMass (p j)) ∧
      (1-2*eta)*(C.card:ℝ)/Λ≤n := by
    have h := robust_mixture_information C hC D t b r ht E T L hlocal hL hdepth hD
      ν hν hν1 k hk hk1 hks hunif w p hw hw1 hp hp1 hmix eta heta heta' hs
    change max 0 ((1-2*eta)*(Real.log (C.card:ℝ)-Real.log Λn)-Real.log 2)≤
      H ν-∑ j,w j*H (prodMass (p j)) ∧
      (1-2*eta)*(C.card:ℝ)≤(Fintype.card (Fin n):ℝ)*Λn at h
    refine ⟨(max_le_max le_rfl ?_).trans h.1,?_⟩
    · have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hlog (Real.log (C.card:ℝ))) hpos
      linarith
    · apply (div_le_iff₀ (by linarith : 0<Λ)).mpr
      have hc := h.2
      rw [Fintype.card_fin] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left hΛle (by positivity))
  have hinfo : max 0 ((1-2*eta)*(Real.log (C.card:ℝ)-Real.log Λ)-Real.log 2)≤wynerGen ν := by
    rw [← wynerCI_eq_wynerGen]
    unfold wynerCI
    apply le_csInf (wynerSet_nonempty ν hν hν1)
    rintro s ⟨n,w,p,hw,hw1,hp,hp1,hmix,rfl⟩
    have h := (hm n w p hw hw1 hp hp1 hmix).1
    rw [mutInfo_eq p hp1 w hw1]
    have he : (fun z => ∑ j,w j*prodMass (p j) z)=ν := funext (fun z => (hmix z).symm)
    rw [he]
    exact h
  refine ⟨?_,fun n w p hw hw1 hp hp1 hmix => (hm n w p hw hw1 hp hp1 hmix).2⟩
  apply (le_div_iff₀ hlog2).mpr
  rw [max_mul_of_nonneg _ _ hlog2.le,zero_mul]
  apply max_le
  · exact (le_max_left _ _).trans hinfo
  · rw [Real.log_div hM.ne' (by linarith : Λ≠0)]
    have he : ((1-2*eta)*((Real.log (C.card:ℝ)-Real.log Λ)/Real.log 2)-1)*Real.log 2 =
        (1-2*eta)*(Real.log (C.card:ℝ)-Real.log Λ)-Real.log 2 := by
      field_simp <;> ring
    rw [he]
    exact (le_max_right _ _).trans hinfo

end Main
end
end Nightfall.TC21
#print axioms Nightfall.TC21.robust_representation_obstruction
