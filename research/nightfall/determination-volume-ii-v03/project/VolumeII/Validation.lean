import VolumeII.Base
import VolumeII.RigData
namespace VolumeII.Rig
/-! Exact consequences of the supplied decimal scores, scaled by 10^20.
The fitted coefficients themselves are external numerical evidence. -/
def limit : ℕ := 25 * 10^18
def candidates := panels.filter fun (_,_,_,_,w) => w ≤ limit
def sensitive := stress.filter (fun e => limit < e.1)
def empirical := stats == [(215,165,0),(265,195,0),(352,270,0),(215,157,87),(402,293,402)] &&
  panels.length == 25 && (panels.map Prod.fst).eraseDups.length == 25 &&
  panels.all (fun (_,m,o,_,_) => limit < m && m ≤ o) &&
  (panels.filter fun (_,_,_,n,_) => n ≤ limit).length == 15 &&
  candidates.map Prod.fst == [13] && stress.length == 402 && sensitive.length == 293 &&
  stress.all (fun e => decide (limit < e.1) == (e.2 == 1))

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem recorded : empirical = true := by decide +kernel

theorem deletion (L item threshold : ℝ) :
    threshold < (402*L-item)/401 ↔ item < 402*L-401*threshold := by
  constructor <;> intro h <;> linarith

theorem ridge_zero {I : Type} [Fintype I] (loss penalty : ℝ) (β : I → ℝ)
    (h : 0 < penalty) (r : 0 ≤ loss)
    (optimal : loss + penalty * (∑ i, (β i)^2) ≤ 0) :
    loss = 0 ∧ ∀ i, β i = 0 := by
  have s := Finset.sum_nonneg (s:=Finset.univ) (f:= fun i => (β i)^2)
    (fun i _ => sq_nonneg _)
  have b : ∑ i, (β i)^2 = 0 := by nlinarith
  constructor
  · rw [b] at optimal;linarith
  · intro i
    have l := Finset.single_le_sum (f:=fun j => (β j)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    nlinarith

theorem study_scope :
    215+265+352+215+402 = 1449 ∧ 5*441 = 2205 ∧ 3*60=180 ∧
    5*60 = 300 ∧ 4*(24+12+3+1) = 160 ∧ (87/215 : ℚ)/2 = 87/430 := by norm_num
end VolumeII.Rig
