import GSPActualAccess

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano

/-- Hamming converse for an actual uniform binary register, with arbitrary
finite side information independent of that register. D is the actual
average coordinate error after conditioning the other registers and seeds.
This is the entropy lower bound clause of Proposition 5.5, not the prefix
attainment or the network-to-code reduction. -/
theorem hamming_converse_55 {M S : Type} [Fintype M] [DecidableEq M] [Fintype S]
    (n : ℕ) (hn : 0<n) (b : ℕ)
    (weight : S → ℝ) (hw : ∀ s,0≤weight s) (hw1 : ∑ s,weight s=1)
    (p : S → (Fin n → ZMod 2) × M → ℝ)
    (hp : ∀ s x,0≤p s x) (hp1 : ∀ s,∑ x,p s x=1)
    (hunif : ∀ s,sliceMass Prod.fst (p s)=uniform (Fin n → ZMod 2))
    (guess : S → Fin n → M → ZMod 2)
    (hcard : Fintype.card M≤2^b) :
    let D := (∑ i : Fin n,∑ s,weight s*accessError (p s) (guess s) i)/(n:ℝ)
    (n:ℝ)*(Real.log 2-binaryEntropy D)≤(b:ℝ)*Real.log 2 := by
  classical
  dsimp only
  let E := fun i : Fin n=>∑ s,weight s*accessError (p s) (guess s) i
  let D := (∑ i,E i)/(n:ℝ)
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have hE : ∀ i,E i∈Set.Icc (0:ℝ) 1 := by
    intro i
    constructor
    · exact Finset.sum_nonneg (fun s _=>mul_nonneg (hw s)
        (access_error_mem (p s) (hp s) (hp1 s) (guess s) i).1)
    · change (∑ s,weight s*accessError (p s) (guess s) i)≤1
      conv_rhs => rw [←hw1]
      exact Finset.sum_le_sum (fun s _=>by
        simpa using mul_le_mul_of_nonneg_left
          (access_error_mem (p s) (hp s) (hp1 s) (guess s) i).2 (hw s))
  have hW : ∑ _i : Fin n,(n:ℝ)⁻¹=1 := by
    simp [Finset.sum_const,nsmul_eq_mul,hN.ne']
  have hj := (fano_concave 2).le_map_sum
    (t := (Finset.univ : Finset (Fin n)))
    (w := fun _=>(n:ℝ)⁻¹) (p := E)
    (fun _ _=>inv_nonneg.mpr hN.le) hW (fun i _=>hE i)
  simp only [smul_eq_mul,←Finset.mul_sum] at hj
  have hJ : (∑ i,fanoTerm 2 (E i))≤(n:ℝ)*fanoTerm 2 D := by
    have hj' : (n:ℝ)⁻¹*(∑ i,fanoTerm 2 (E i))≤fanoTerm 2 D := by
      simpa [D,div_eq_mul_inv,mul_comm] using hj
    calc
      _ = (n:ℝ)*((n:ℝ)⁻¹*(∑ i,fanoTerm 2 (E i))) := by
        rw [←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hj' hN.le
  have hc := actual_access_side weight hw hw1 p hp hp1 hunif guess
  change (n:ℝ)*Real.log (Fintype.card (ZMod 2))-∑ i,fanoTerm (Fintype.card (ZMod 2)) (E i)≤Real.log (Fintype.card M) at hc
  rw [ZMod.card] at hc
  have hM : Nonempty M := by
    by_contra! h
    haveI : IsEmpty M := ⟨fun x=>h ⟨x⟩⟩
    have hs : Nonempty S := by
      by_contra! he
      haveI : IsEmpty S := ⟨fun x=>he ⟨x⟩⟩
      simp at hw1
    obtain ⟨s⟩ := hs
    have hh := hp1 s
    simp at hh
  letI : Nonempty M := hM
  have hlog : Real.log (Fintype.card M)≤(b:ℝ)*Real.log 2 := by
    have ha : 0<(Fintype.card M:ℝ) := by positivity
    have hb : (Fintype.card M:ℝ)≤(2:ℝ)^b := by exact_mod_cast hcard
    have hl := Real.log_le_log ha hb
    rwa [Real.log_pow] at hl
  have hbin : fanoTerm 2 D=binaryEntropy D := by simp [fanoTerm]
  rw [hbin] at hJ
  change (n:ℝ)*(Real.log 2-binaryEntropy D)≤_
  linarith

end Nightfall.GSP.Manuscript
