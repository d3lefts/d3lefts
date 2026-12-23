# Exact shadow collision certificates (2026-12-02 Central)
Credit: Dot rational autocorrelation certificates; author-relayed Claude avoiding subspaces; ChatGPT independent author-side exact integer Walsh implementation. Recovered from Generation and Extraction v5.1 TeX, Proposition shadow34 and Fourier dual. Locked v5 is unchanged.

For V=F2^16, M=65536, let B_k be the pure tensor rank ball. For k>=3, support is forced onto the code, Wyner information equals hidden-law Shannon entropy, and feasible pi has Walsh moments pi_hat(u)=0 on B_k minus {0}, pi_hat(0)=1. If F>=0, F(0)=D>0, F_hat(u)<=0 outside B_k, let q be XOR of two independent pi secrets. Then q(0)=sum pi(x)^2, q_hat=pi_hat^2>=0. Fourier orthogonality yields D sum pi(x)^2 <= E_q F <= F_hat(0)/M. Jensen yields H(pi)>=log2(MD/F_hat(0)). This is all-law collision/entropy certification, not max-atom optimization.

Use GL(2,2)^4 semidirect S4 orbits with least decimal representatives. F(0)=D; each listed z is total orbit weight, uniformly divided over orbit, others zero:
- k=3 D=1: (1,23),(6,24),(24,48),(384,12),(386,10),(406,10).
- k=4 D=41: (1,243),(107,36).
Avoiding subspace bases (hex):
- k=3 bb0b,fac8,cb0c,20b2,dc63,0869. 51 rank-four and 12 rank-five nonzero elements; uniform annihilator entropy 10.
- k=4 b66d,0bb6. Two rank-five and one rank-six elements; uniform annihilator entropy 14.

| k | Collision cap | Shannon shadow bits |
|---|---|---|
| 3 | 1/512 | [9,10] |
| 4 | 5/41984 | [log2(41984/5),14] |
| 5 | inherited | exactly 14 |
| >=6 | inherited | exactly 16 |

Hence U(B3) in {6,7}; U(B4)=2. The best uniform affine k=4 shadow is exactly 14 bits, unrestricted optimum unresolved. The prior 8.998418923 and 12.583829542 lower estimates are superseded. The exact max-atom optima and affine convex-hull separation of PR #1321 remain valid, and do not imply a strict Shannon-entropy gap.

Replay: node check_shadow_collision.cjs. Exact 81-generator BFS on 65536 masks, 30 orbits, scaled Walsh signs checked at 41442 and 3912 excluded frequencies, scale 15552 and 1296, max excluded zero, F_hat(0)=128 and 320. Direct dot-product comparisons at all 30 representatives for each case; both bases verified. Integer values remain within safe integer range; decimals are display only. See receipt.json. No independent non-author review, Lean certification, or worldwide priority claim; classical Fourier LP and Delsarte-style antecedents credited.
