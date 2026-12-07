import GERankBallCount

namespace Nightfall.GEv6.RankBallCount
open Finset
noncomputable section

/-- Count transport for the characteristic-two rank-two orbit theorem.
Every unordered pair is assigned to its one-, two-, or at-least-three-site
stratum. The only collision multiplicities used are one and three. -/
theorem exact_two_step_count_from_pair_strata (L n d1 d2 d3 b2 r2 rankBall : ℕ)
    (hpair : (2:ℝ)*(d1+d2+d3 : ℝ) = (n:ℝ)*((n:ℝ)-1))
    (h1 : (d1:ℝ) = (n:ℝ)*L)
    (h2 : (d2:ℝ) = 2*(n:ℝ)*(L.choose 2))
    (htri : (3:ℝ)*b2 = d2)
    (hRank : (r2:ℝ) = (b2:ℝ)+d3)
    (hBall : (rankBall:ℝ) = 1+(n:ℝ)+r2) :
    (r2:ℝ) = (n:ℝ)/2*((n:ℝ)-1-2*(L:ℝ)) -
      (4*(n:ℝ)/3)*(L.choose 2) ∧
    (rankBall:ℝ) = 1+(n:ℝ)+((n:ℝ)/2*((n:ℝ)-1-2*(L:ℝ)) -
      (4*(n:ℝ)/3)*(L.choose 2)) := by
  constructor <;> nlinarith only [hpair,h1,h2,htri,hRank,hBall]

end
end Nightfall.GEv6.RankBallCount
