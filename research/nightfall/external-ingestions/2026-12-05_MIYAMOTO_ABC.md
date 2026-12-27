# Miyamoto ABC-RESEARCH — source and status
**Intake:** 2026-12-05, user-provided link (archived user intake).
**Primary source:** [Miyamoto-Renya/ABC-RESEARCH](https://github.com/Miyamoto-Renya/ABC-RESEARCH/tree/03dcf73fd5936451454d073fc4ab91b88cb5f590), immutable commit 03dcf73fd5936451454d073fc4ab91b88cb5f590, 2026-12-05; README blob 8cdad7bbaaa9025facd8610bb8b11064763e10db.

The pinned repository claims a quantitative weak abc estimate log log c ≪ (log R) log_3 R / log_2 R, using cyclic ideals, slab Cartesian fat-point evaluation, height determination and effective archimedean/p-adic Baker and Padé machinery. Its README reports no sorry and standard axioms; toolchain Lean 4.37.0-rc1. The previous December 5 review reported that all four then-visible Lean CI runs failed, while blueprint CI succeeded. This status is historical, not a fresh CI test or a rejection of the mathematics. No full source build was rerun here.

The same prior review reported independent modular rank checks: (m,q)=(2,2): 90×34 rank 34; (2,3): 182×72 rank 72; (3,2): 478×200 rank 200; shifted first case 90×34 rank 34 modulo 1009. These finite examples do not prove the general rank or arithmetic height claims and were not newly rerun.

Comparison: Héctor Pasten's [December 1 preprint](https://arxiv.org/abs/2612.02284v1) claims log log c ≪ log R / log log R in its abstract, asymptotically stronger than the displayed Miyamoto estimate by the iterated-log factor. Neither displayed bound is the full abc conjecture. A later Alpöge corpus makes distinct claims with distinct evidence; don't conflate these.

NIGHTFALL transfer: evaluate how filtered linear observability, rank/determinant lower bounds and finite-certificate obstructions enter quantitative arithmetic height determination. This is a source-lead, not a newly certified theorem or a novelty claim.
