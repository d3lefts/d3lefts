# Related tensor geometry — retained proof inventory, not a quantum terminal

The review intentionally keeps these results out of the main mathematical flow of Paper V. They may support a later paper about conditioning and representation obstructions. The following are source-pinned, scoped evidence, not new assertions of historical novelty.

## Sharp row-subspace intersections
For the recursively defined binary subcube tensor family R_L, alpha=log_2(3), arbitrary binary linear subspace W and affine translate a+W:

- |R_L intersect W| <= dim(W)^alpha.
- |R_L intersect (a+W)| <= (dim(W)+1)^alpha.
- Sharpness of the exponent follows from |R_L|=3^L at full dimension 2^L.

PR [977](https://github.com/d3lefts/d3lefts/pull/977), head `9e15771d3c818143d3c6d2fc250224bbe17c17ce`, [run 44739986591](https://github.com/d3lefts/d3lefts/actions/runs/44739986591), named `all_levels_sharp`, `all_levels_affine_sharp`. PR [978](https://github.com/d3lefts/d3lefts/pull/978), head `918054f4ca379ce62bbe18a301c91f8ced0becc6`, [run 44741027976](https://github.com/d3lefts/d3lefts/actions/runs/44741027976), named `all_levels_cardinality`, `full_space_extremizer`. For the original numeric bitmask implementation, the source notes a separate all-depth identification obligation; these certificates are for the recursive vector family. Proof mechanism: three slices (v,0),(0,v),(v,v), pairwise rank budget and convexity with exponent log_2 3.

## Polynomial secant intersections
For the same recursive row family, |(R_L+R_L) intersect (a+W)| <= 1+12L(dim(W)+1)^4. PR [980](https://github.com/d3lefts/d3lefts/pull/980), head `76a5602d22e860ab698ec8ccfdda1111ae374df9`, actual workflow [44789814739](https://github.com/d3lefts/d3lefts/actions/runs/44789814739) compiles and kernel checks `all_levels_nonzero_secants_quartic` and `all_levels_secant_affine_quartic`. The paper note in the PR predates that terminal scoped receipt. The sharper real exponent 2 log_2 3 is a paper-level refinement only. For L>=1, R_L+R_L=(R_L union {0})+(R_L union {0}); a nonzero quotient pair can be lifted by choosing representatives, so the number of distinct ordered quotient pair representations is at most the original ordered M times the number of distinct original sums in the target affine coset. This latter transfer is a paper observation, not a certified quantum result. The six-way proof distinguishes three pure slices and three mixed-product branches; counting distinct sums is not equivalent to bounding arbitrary coherent operator energy.

## Other recovered branches not incorporated
- PR [958](https://github.com/d3lefts/d3lefts/pull/958), head `2f148ad0813c2fd14521783c9e63d2b7226cc032`, frame obstruction c >= [q*2^(q-1)/(2^q-1)]^L for its specified (c,c',h) frames with h>=3c. Paper proof, not a lower bound for unrestricted classical simulation. It needs the complete frame definition and independent review before future publication.
- PR [961](https://github.com/d3lefts/d3lefts/pull/961), head `9779c65691e82879c13d32ccac96a01b1dc7ff8d`: one-query influence and random row-set corollaries; useful but not essential to the two-query manuscript. Its paid quotient and paired-label mechanisms are used with explicit original-query accounting in v2.
- PR [996](https://github.com/d3lefts/d3lefts/pull/996), same-stage dephasing: superseded as a sufficient simulator by the full two-query operator proof, but its decomposition remains a research tool.

These source receipts were reviewed in the repository, not rebuilt locally. No claim that any of these geometric certificates proves the entire two-query theorem.
