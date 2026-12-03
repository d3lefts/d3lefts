# Nonlinear shadow frontier — 2026-12-02, v1.0

Owner: Devin J. Wright. Discovery and author-side certificate construction: ChatGPT with owner direction. Locked Generation and Extraction v5 is unchanged. This is a post-v5 research checkpoint, not a publication, independent mathematical review, Lean receipt, or worldwide priority claim.

## Objective and scope

Resolve finite order-four shadow optimization beyond uniform affine sources. Baseline: [task-relative duality](../FLAGSHIP_TASK_RELATIVE_DUALITY_20261202.md), PR #1320, main snapshot a752eb625ff94d7c2a204661af8cdc9220cf2fb1, which establishes exact Shannon shadow common information at locality five (14 bits), but leaves localities three and four open. Work with V=F2^(16), the coefficient space of the order-four binary tensor code, N=65536, R the 81 pure nonzero tensors and B_k the sums of at most k elements of R. The original source is uniform on the evaluation code. For k>=3 line constraints imply all marginal-matched sources have this code support. Therefore matching k-marginals is equivalent to vanishing Fourier coefficients at every nonzero element of B_k. Scalar-coordinate Wyner information equals Shannon entropy on this support, because its minimum Hamming distance excludes nontrivial product rectangles.

Target in this checkpoint is **maximum point mass**, equivalently minimum Renyi min-entropy, not the Shannon entropy objective. An affine-only restriction is tested against exact rational primal and dual certificates. The LP proposes candidates but contributes no trust to the checker. Stop at exact certificates; independent non-author replay and same-scope literature comparison remain separate gates. The earlier autocorrelation bound for locality three was not improved by simple max-atom optimization; it is a different Shannon lower-bound route.

## Exact result and proof

Write mu(x)=f(x)/N, with f(x)=1+sum_{u outside B_k} a_u (-1)^(u dot x). Feasibility is f>=0, which along with the constant coefficient ensures total mass one. Translation of mu preserves feasibility, hence it suffices to maximize f(0). For any nonnegative function y on V whose unnormalized Walsh transform satisfies Walsh(y)(u)=-1 outside B_k,

    0 <= sum_x y(x) f(x) = sum_x y(x) - sum_{u outside B_k} a_u.

Thus f(0)<=1+sum_x y(x). A primal with equality and this dual yield an exact global optimum over ALL feasible laws. Neither proof assumes the optimum is orbit-invariant: the primal and dual are simply explicit witnesses. The checker generates the 30 orbits of GL(2,2)^4 semidirect S4, expands rational primal Fourier coefficients per orbit and dual total weights uniformly per orbit, checks all 65536 entries by exact integer Walsh transforms, and checks feasibility, normalization, and equality. No external optimization package is needed. The certificate arrays are in the checker itself.

| k | optimal density at zero | optimal atom | min-entropy (bits) |
|---|---:|---:|---:|
| 3 | 31488/235 | 123/60160 | 8.93400244122576 |
| 4 | 2752/251 | 43/257024 | 12.545278799248674 |
| 5 | 4 | 1/16384 | 14 |

These give lower bounds on Shannon entropy, but the optimizing point-mass laws need not minimize Shannon entropy.

## Affine restriction obstruction

Let S=V minus B_4, the 3912 tensors of rank at least five. Translate any tensor-rank-distance-five code to contain zero. Its remaining points belong to S and must be pairwise adjacent in the graph on S where x,y are adjacent exactly if x+y belongs to S. The checker constructs every forward adjacency bitset, enumerates every triangle, and verifies the intersection of the three forward-neighbor sets is empty. This excludes four-cliques and hence five-element codes (including nonlinear codes). It verifies 490560 edges, 1678112 triangles and zero four-cliques. A four-element code is the subspace {0,1643,51069,49430}, decimal coefficient masks. All six nonzero pairwise differences lie in S. Thus the exact maximum code cardinality is four.

A uniform affine shadow on a coset of L<=V has Fourier support L^perp; admissibility requires L^perp intersect B_4={0}. Therefore dim L^perp<=2 and its atoms are at most 2^-14. The witness subspace above attains this bound via its annihilator. The upper bound is preserved by arbitrary convex mixtures of individually admissible uniform affine shadows. The exact unrestricted maximum atom exceeds it by 2752/1004 = 688/251 = 2.741035856573705... . In particular the feasible-shadow polytope is not the convex hull of its uniform affine shadows. This is a separation in point mass and min-entropy; a strict separation of Shannon entropy is not established. The minimum Shannon entropy at k=4 is between 12.545278799248674 and 14 bits; the lower bound may be strengthened by separate certificates. The preceding k=5 Shannon result is unchanged.

## Verification and provenance

Run from this directory: python3 -I check_shadow_frontier.py (do not disable Python assertions). Standard library only. The author-side replay in the archive turn reproduced receipt.txt byte for byte. Exact cumulative ball sizes [1,82,2350,24094,61624,65512,65536]. The checker reconstructs the graph without orbit reduction. Source SHA256 0b0a24dcd2add2bc5fcc15761cbf1009a89234a1fbe77c40922c6baef967b5e0; receipt SHA256 7241150a411098bd0db0ffa671905a16f75e58544c2b1f043094cb3ef2e787ab. Reproducible author-side check, not independent review. A second checker should use a different tensor constructor, direct signed dot-products for selected orbit representatives, and an independently implemented clique exclusion.

## Prior art and next test

Closest comparator from discovery-session search: Byrne and François, *The multilinear forms Cayley graph and the eigenvalue method for tensor codes* (July 2026), https://arxiv.org/abs/2607.03479. The revised full text was inaccessible in that session; indexed descriptions explicitly address distance-five bounds. Thus coding-theoretic priority is unresolved. Classical Walsh LP/duality, Cayley graph codes and orthogonal-array moment methods are established. The exact nonlinear maximum-atom optima and affine convex-hull separation in this shadow common-information setting are candidate contributions, not priority-certified. No claim of resolving optimized mixed representations or general CI. Next decisive test: exhibit a feasible law with Shannon entropy strictly below 14 bits at k=4, or prove a matching all-law Shannon lower bound. Do not infer the former from the non-dyadic min-entropy separation. Preserve v5 and seek independent audit.
