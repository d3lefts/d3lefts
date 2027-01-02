# Unconditional global linear asymmetric zero excess for unequal Dedekind zetas

Both local signs now yield independent global linear lower bounds up to height T by finite disjoint tiling. The generic log-log tiling and actual native global theorem (2 named endpoints, 353 cumulative) passed Lean 4.34.1 and independent kernel replay, standard axioms only. Actual ordinary completed Dedekind zero multiplicity differences on full complex points; same-degree distinct ordinary zeta functions, no extra equal-signature or RH assumption. The prior source-pinned local theorem is a06592b651cbbe7ad1ba8d8d26f21d8a608345. General Artin/automorphic claims are not covered by this certificate.

## GlobalLoglogTiling.lean
```lean
import LoglogWidth

noncomputable section
open Filter Finset
open scoped Topology
namespace Nightfall.V21.Native

/-- A genuine log-log local counting lower bound on a nonnegative
    occurrence weight yields a global linear lower bound, by disjoint
    finite witnesses rather than implicit assumptions of local finiteness. -/
theorem global_linear_from_loglog {α:Type*} (r m:α→ℝ) (A c:ℝ)
    (hA:0<A) (hc:0<c)
    (hlocal:∀ᶠ U:ℝ in atTop, ∃ W:Finset α,
        (∀ z∈W, |r z-U|<A*Real.log (Real.log U)) ∧
        c*Real.log (Real.log U)≤∑ z∈W,m z) :
    ∀ᶠ T:ℝ in atTop,∃ S:Finset α,
      (∀ z∈S,0≤r z ∧ r z≤T) ∧ (c/(32*A))*T≤∑ z∈S,m z := by
  classical
  obtain ⟨U0,hU0⟩ := eventually_atTop.mp hlocal
  have hbig := Real.isLittleO_log_id_atTop.bound (c:=1/(16*A)) (by positivity)
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 2)),eventually_ge_atTop (2*U0),hbig] with T hT hT0 hsmall
  let L := Real.log T
  let l := Real.log L
  have hTp : 0<T := (Real.exp_pos _).trans_le hT
  have hL : Real.exp 2≤L := by
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT)
  have hL2 : 2≤L := by linarith [Real.add_one_le_exp (2:ℝ)]
  have hl : 2≤l := by exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hL)
  have hlp : 0<l := by linarith
  have hlL : l≤L := (Real.log_le_sub_one_of_pos (by linarith : 0<L)).trans (by linarith)
  let H := A*l
  have hHp : 0<H := by dsimp [H]; positivity
  have hsmall' : 16*H≤T := by
    change ‖Real.log T‖≤ 1/(16*A)*‖T‖ at hsmall
    rw [Real.norm_of_nonneg (show 0≤Real.log T by linarith),Real.norm_of_nonneg hTp.le] at hsmall
    rw [one_div,mul_comm] at hsmall
    have h1 := (le_div_iff₀ (by positivity : 0<16*A)).mp (by simpa [div_eq_mul_inv] using hsmall)
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_left hlL (show 0≤16*A by positivity)]
  let N := ⌊T/(8*H)⌋₊
  have hq : 2≤T/(8*H) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hNle : (N:ℝ)≤T/(8*H) := Nat.floor_le (by positivity)
  have hNgt : T/(8*H)<(N:ℝ)+1 := Nat.lt_floor_add_one _
  have hNlow : T/(16*H)≤(N:ℝ) := by
    have h := hNgt
    have hhalf : T/(16*H)=T/(8*H)/2 := by field_simp; ring
    rw [hhalf]
    linarith
  let u (i:Fin N) : ℝ := T/2+(2*(i:ℕ)+1)*H
  have hu (i:Fin N) : T/2≤u i ∧ u i+H≤T := by
    have hi : ((i:ℕ):ℝ)+1≤(N:ℝ) := by exact_mod_cast i.isLt
    have hN := (le_div_iff₀ (by positivity : 0<8*H)).mp hNle
    have hi' := mul_le_mul_of_nonneg_right hi hHp.le
    dsimp [u]
    constructor
    · linarith [show 0≤(2*((i:ℕ):ℝ)+1)*H by positivity]
    · nlinarith
  have hlog2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hlogu (i:Fin N) : l/2≤Real.log (Real.log (u i)) ∧ Real.log (Real.log (u i))≤l := by
    have hu0 : 0<u i := by linarith [(hu i).1]
    have hlow : L-Real.log 2≤Real.log (u i) := by
      rw [← Real.log_div hTp.ne' (by norm_num : (2:ℝ)≠0)]
      exact Real.log_le_log (by positivity) (hu i).1
    have hloglow : L/2≤Real.log (u i) := by linarith
    have hlu : 0<Real.log (u i) := by linarith
    have hlower : l-Real.log 2≤Real.log (Real.log (u i)) := by
      rw [← Real.log_div (by linarith : L≠0) (by norm_num : (2:ℝ)≠0)]
      exact Real.log_le_log (by positivity) hloglow
    refine ⟨by linarith,?_⟩
    apply Real.log_le_log hlu
    exact Real.log_le_log hu0 (by linarith [(hu i).2])
  have hW (i:Fin N) := hU0 (u i) (by linarith [(hu i).1])
  choose W hWwin hWmass using hW
  have hwin (i:Fin N) (z:α) (hz:z∈W i) : |r z-u i|<H := by
    exact (hWwin i z hz).trans_le (mul_le_mul_of_nonneg_left (hlogu i).2 hA.le)
  have hdis : ∀ i∈(univ:Finset (Fin N)),∀ j∈(univ:Finset (Fin N)), i≠j→Disjoint (W i) (W j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro z hzi hzj
    have hzi' := abs_lt.mp (hwin i z hzi)
    have hzj' := abs_lt.mp (hwin j z hzj)
    have hne : (i:ℕ)≠(j:ℕ) := fun h=>hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hij'|hji
    · have hh : ((i:ℕ):ℝ)+1≤(j:ℕ) := by exact_mod_cast hij'
      have hh' := mul_le_mul_of_nonneg_right hh hHp.le
      dsimp [u] at hzi' hzj'
      nlinarith
    · have hh : ((j:ℕ):ℝ)+1≤(i:ℕ) := by exact_mod_cast hji
      have hh' := mul_le_mul_of_nonneg_right hh hHp.le
      dsimp [u] at hzi' hzj'
      nlinarith
  let S := (univ:Finset (Fin N)).biUnion W
  refine ⟨S,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    have hh := abs_lt.mp (hwin i z hi)
    have hh' := (hu i).2
    have hpos : H≤u i := by dsimp [u]; nlinarith [mul_nonneg (show 0≤((i:ℕ):ℝ) by positivity) hHp.le]
    constructor <;> linarith
  · unfold S
    rw [Finset.sum_biUnion hdis]
    have hmass (i:Fin N) : c*(l/2)≤∑ z∈W i,m z :=
      (mul_le_mul_of_nonneg_left (hlogu i).1 hc.le).trans (hWmass i)
    calc
      c/(32*A)*T ≤ (N:ℝ)*(c*(l/2)) := by
        have hh := mul_le_mul_of_nonneg_right hNlow (show 0≤c*(l/2) by positivity)
        have he : T/(16*H)*(c*(l/2))=c/(32*A)*T := by dsimp [H]; field_simp [hA.ne',hlp.ne']; ring
        rwa [he] at hh
      _ = ∑ _ : Fin N,c*(l/2) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _=>hmass i)

#print axioms global_linear_from_loglog
end Nightfall.V21.Native

```

## NativeGlobalExcess.lean
```lean
import NativeUnequalZeta
import GlobalLoglogTiling

noncomputable section
open NumberField Complex Filter
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open Nightfall.V21.Native
open scoped Topology
namespace Nightfall.V21.Dedekind

/-- Global linear lower bounds for each sign of the excess multiplicity,
    as a direct disjoint-tiling consequence of the unconditional local
    unequal-zeta theorem. All points have their full complex coordinates. -/
theorem native_unequal_zeta_global_both
    (K L:IntermediateField ℚ Qbar) [NumberField K] [NumberField L]
    (hd:Module.finrank ℚ K=Module.finrank ℚ L)
    (hne:dedekindZeta K≠dedekindZeta L) :
    ∃ ξK ξL:ℂ→ℂ,(1:Hecke K).IsXi 1 0 ξK ∧ (1:Hecke L).IsXi 1 0 ξL ∧
    ∃ c>0, ∀ᶠ T:ℝ in atTop, ∃ WK WL:Finset ℂ,
      (∀ z∈WK,0≤z.im ∧ z.im≤T) ∧
      (∀ z∈WL,0≤z.im ∧ z.im≤T) ∧
      c*T ≤ ∑ z∈WK,
        max (((MeromorphicOn.divisor ξK Set.univ) z:ℝ)-((MeromorphicOn.divisor ξL Set.univ) z:ℝ)) 0 ∧
      c*T ≤ ∑ z∈WL,
        max (((MeromorphicOn.divisor ξL Set.univ) z:ℝ)-((MeromorphicOn.divisor ξK Set.univ) z:ℝ)) 0 := by
  obtain ⟨ξK,ξL,hK,hL,A,hA,c,hc,hloc⟩ := native_unequal_zeta_loglog_both K L hd hne
  have hlocK : ∀ᶠ U:ℝ in atTop, ∃ W:Finset ℂ,
      (∀ z∈W, |z.im-U|<A*Real.log (Real.log U)) ∧
      c*Real.log (Real.log U) ≤ ∑ z∈W,
        max (((MeromorphicOn.divisor ξK Set.univ) z:ℝ)-((MeromorphicOn.divisor ξL Set.univ) z:ℝ)) 0 := by
    filter_upwards [hloc] with U h
    obtain ⟨WK,WL,hWK,hWL,hcK,hcL⟩ := h
    exact ⟨WK,hWK,hcK⟩
  have hlocL : ∀ᶠ U:ℝ in atTop, ∃ W:Finset ℂ,
      (∀ z∈W, |z.im-U|<A*Real.log (Real.log U)) ∧
      c*Real.log (Real.log U) ≤ ∑ z∈W,
        max (((MeromorphicOn.divisor ξL Set.univ) z:ℝ)-((MeromorphicOn.divisor ξK Set.univ) z:ℝ)) 0 := by
    filter_upwards [hloc] with U h
    obtain ⟨WK,WL,hWK,hWL,hcK,hcL⟩ := h
    exact ⟨WL,hWL,hcL⟩
  have hglobK := global_linear_from_loglog (fun z:ℂ=>z.im)
      (fun z=>max (((MeromorphicOn.divisor ξK Set.univ) z:ℝ)-((MeromorphicOn.divisor ξL Set.univ) z:ℝ)) 0)
      A c hA hc hlocK
  have hglobL := global_linear_from_loglog (fun z:ℂ=>z.im)
      (fun z=>max (((MeromorphicOn.divisor ξL Set.univ) z:ℝ)-((MeromorphicOn.divisor ξK Set.univ) z:ℝ)) 0)
      A c hA hc hlocL
  refine ⟨ξK,ξL,hK,hL,c/(32*A),by positivity,?_⟩
  filter_upwards [hglobK,hglobL] with T h1 h2
  obtain ⟨WK,hWK,hcK⟩ := h1
  obtain ⟨WL,hWL,hcL⟩ := h2
  exact ⟨WK,WL,hWK,hWL,hcK,hcL⟩

#print axioms native_unequal_zeta_global_both
end Nightfall.V21.Dedekind

```
