# General causal information ledger — §8.1 extension, v1.0
Date: 2026-12-05. Research owner Devin J. Wright; AI-assisted derivation, audit and writing. Status: author-side proof candidate; finite numerical falsification passed; independent proof review, Lean and novelty clearance outstanding.

## Provenance and contract
Base manuscript: The Structure of Observation: Matched Laws of Generation, Extraction, and Computational Cost, Observation v5, 35 pages, supplied PDF SHA-256 5289d821f0d5e34b68b66eb38563f23b181a3d02739ad9afda0fc89939303945. §3.1 fixed-latent and roof identities, Theorem 3.4 residual generation and center, Theorem 4.5 signed two-basis balance, §8.1 paired code ledger (pp.24–25), and §12.2 scope. The original code theorem is retained. This checkpoint neither replaces the frozen manuscript nor modifies certification work.

Objective: eliminate uniform/linear/code assumptions from §8.1 while keeping exact operational meanings. Feasible models: arbitrary finite block distributions, finite generating latent, fixed product-coordinate record measurements, arbitrary finite-dimensional mixed states, adaptive read histories. For the pure-state specialization, conditional states must remain pure (efficient coordinate projection), and measuring all remaining coordinates of a laboratory must be rank one. No arbitrary joint observations or incompatible adaptive basis changes. Best previous exact law: W(C)+W(C-perp)=sum cut entropies, with paired causal decrements on uniform affine residuals. New target: exact defect-resolved balance and nonnegative causal losses, plus exact zero-defect nonlinear/nonuniform examples. Standard ingredients: entropy chain rule, Holevo bound, quantum data processing, conditional independence, and previously archived residual-generation identity. No fresh external priority search was performed for this archive; the ingredients are established, novelty of synthesis unverified. Independent audit: derive each cut decrement separately using a fresh cq-channel calculation; test read inside a multi-coordinate lab, mixed states with diagonal records, zero-probability branches, nonoptimal fixed latent, arbitrary phase and support restriction. Finite numerical tests are not proof or independent review. Stop after bounded checks and archive for review. No universal computational matching or new resource-conversion frontier claimed.

## A. Classical causal ledger
All logs base 2. Let X=(X_1,...,X_m) be finite, with p(x|u)=product_i p(x_i|u) for a fixed finite latent U. A deterministic adaptive policy reads one original coordinate at a time; independent policy randomness may be conditioned on. At a reachable history h, X_i denotes the unread record of lab i, including empty records as constants. Conditioning on h imposes coordinate restrictions separately on each lab, so product structure given U survives. Define

    J_h=I(U;X|h)
    T_h=TC(X|h)=sum_i H(X_i|h)-H(X|h)
    D_h=DTC(X|h)=H(X|h)-sum_i H(X_i|X_-i,h)
    R_h=J_h-D_h=sum_i I(U;X_i|X_-i,h)>=0.

For a new coordinate Z in lab i, write X_i=(Z,Y_i) and partial F=F_h-E[F_hZ|h]. Then

    partial J=I(U;Z|h)
    partial T=sum_{j!=i} I(Z;X_j|h)
    partial D=I(Z;X_-i|h)
    partial R=I(U;Z|X_-i,h).

Proof: expand entropies; H(X|U,h)=sum_i H(X_i|U,h) and H(X_i|U,X_-i,h)=H(X_i|U,h) give R. Chain rule gives the first three decrement identities: for D, the joint entropy drops by H(Z|h), the i-th conditional entropy by H(Z|X_-i,h), and the others have no expected change because their conditioning already includes Z. The difference is I(Z;X_-i|h). Conditional independence implies I(Z;X_-i|U,h)=0, so partial J-partial D equals I(U;Z|X_-i,h). Each potential is a nonnegative supermartingale. Choose a Wyner-optimal U at the root to get J_0=C_W(p); do not independently reoptimize J along the fixed-generator ledger. At a full-read terminal history all four potentials vanish.

## B. Mixed-state hybrid correspondence
Let rho_h be the conditional quantum state on remaining coordinate systems, with a fixed local product-coordinate record measurement at each lab. Measurements on disjoint systems commute; a partial read is the corresponding local instrument, retaining unread systems. The full record law at a history must agree with the successive reads (in particular fixed local basis projections have this property). X_i is the outcome of measuring all remaining systems of lab i; Q_-i is the complementary quantum system, still unmeasured in this cq experiment. Define

    B_h=sum_i I(X_i:Q_-i|h)
    Delta_i(h)=I(X_i:Q_-i|h)-I(X_i:X_-i|h)
    Delta_h=sum_i Delta_i(h).

By quantum data processing each Delta_i>=0. Since TC+DTC=sum_i I(X_i:X_-i|h), exact balance is

    B_h+R_h=J_h+T_h+Delta_h.

For a local read Z in i, the expected loss of each individual deficit is explicit. Suppress h. For the measured lab, the joint record is X_i=(Z,Y_i). Since the cq state on Z,Y_i,Q_-i is the same whether read sequentially or together, the chain rule yields

    partial Delta_i=I(Z:Q_-i)-I(Z:X_-i)>=0.

For j!=i, let M_Z:Q_-j -> Z Q'_-j be the read channel with classical outcome and residual complementary quantum systems. The classical comparison is unchanged under splitting its record into (Z,X'_-j). Applying the cq and classical chain rules gives

    partial Delta_j=I(X_j:Q_-j)-I(X_j:Z Q'_-j)>=0.

The last inequality is data processing for the local channel M_Z. Summation gives partial Delta>=0, and partial B=partial T+partial D+partial Delta. Every displayed identity telescopes under finite adaptive policies, including early stopping with stopped histories padded by identity steps. In particular, for full readout B_T=Delta_T=0. This is a hybrid information identity for mixed states, NOT an identification of B with entanglement of formation or any intrinsic basis-independent resource measure.

## C. Pure-state specialization
Suppose every conditional state rho_h is pure and the complete local record measurement is rank one (e.g. computational-basis projective reads on factorized systems). Then conditioning on a full lab outcome leaves a pure complementary state, so I(X_i:Q_-i|h)=S(rho_i,h). Set E_h=sum_i S(rho_i,h). The exact law is

    E_h+R_h=J_h+T_h+Delta_h
    partial E=partial D+partial T+partial Delta.

For a read Z in lab i, using purity before and after the read,

    partial E=I(Z:Q_-i|h)+sum_{j!=i} I(Z:Q_j|h).

Indeed, the i-th cut entropy can be computed on Q_-i, whose average state is unchanged by the local read. All other one-lab reduced states are also unchanged on average. The entropy difference is precisely the corresponding Holevo information. The terms measuring losses of B and Delta are basis dependent. For arbitrary phases even a law on a linear support need not saturate the balance: a two-qubit uniform product record can have either a product amplitude state or the entangled state (|00>+|01>+|10>-|11>)/2. The latter has Delta=2, not zero. The original canonical uniform affine code states do saturate with R=Delta=0.

## D. Optimized Wyner cost and reoptimization savings
At h let W_h=C_W(p_{X|h}), and choose an optimal local latent U_h (finite attainment as in v5 §2). Restricting the generating mixture after a local coordinate read remains feasible, so

    W_h-E[W_hZ|h]=I(U_h;Z|h)+A_h,
    A_h=E_Z[I(U_h;X_unread|h,Z)-W_hZ]>=0.

This follows by adding and subtracting the expected cost of the restricted latent and applying the chain rule. Thus optimized posterior Wyner information is a supermartingale for these local reads. The extra term is the gain from changing the representation, not information extracted from a fixed latent. Joint conditioning can induce dependence and is excluded.

## E. Exact nonlinear, nonuniform zero-defect family
Let Omega be any finite support such that x_-i=x'_-i implies x_i=x'_i for every lab i. Choose any law p on Omega (including nonuniform weights and smaller support), and arbitrary phases phi. The pure state has amplitudes sqrt(p(x)) exp(i phi(x)). Then

    C_W(p)=DTC(p)=H(X)
    E=sum_i H(X_i)=C_W(p)+TC(p).

Proof: every nontrivial product rectangle contains two distinct words differing in just one lab. The hypothesis forbids this, so every generating conditional product law is a point mass and I(U;X)=H(X). Every H(X_i|X_-i)=0. For each cut, distinct x_i values correspond to amplitude vectors with disjoint complementary support; thus the reduced state is diagonal with eigenvalues p(X_i), irrespective of phases. Conditioning on fixed coordinate histories preserves the support condition, so the equalities persist under adaptive reads. This covers weighted Latin-square graph supports, nonlinear error-detecting codes and arbitrary alphabets, with phases. A root latent U=X gives J_h=H(X_unread|h), R=Delta=0. This family is sufficient, not a classification of all zero-defect states. The original uniform affine code theorem also allows private local degrees of freedom and is recovered separately through its shortened-code rank identities: fixed coset latent yields J=W(C_h)=D, dual capacity equals T, and each cut has I=S.

## F. Evidence and controls
Reproduce: node check_general_ledger.cjs
The checker was executed in the authoring JavaScript runtime before uploading the identical function source and Node wrapper. Seed 20261205. Result:
- 400 classical reads: 100 two-latent block-product mixtures on four binary coordinates, three labs with one two-coordinate lab; independently evaluate joint and conditional entropies.
- 96 quantum reads: 12 arbitrary complex pure states and 12 rank-three mixtures on the same partition, four possible coordinate reads each; evaluate partial traces, cq Holevo information and von Neumann entropy using a real symmetric embedding and Jacobi diagonalization.
- 32 weighted ternary Latin-square support controls: exact complement uniqueness and numerical entropy identities. No simulation of arbitrary phase vectors in this control; phase-independence is analytic.
- Max identity residual 7.993605777301127e-15; minimum tested nonnegativity gap 1.9561698528375304e-9; tolerance 1e-8; no detected failures.
The tests use full-support random draws and do not exhaust arbitrary histories or quantum channels. They are author-side numerical checks, not independent, exact/interval or kernel certification. Earlier chat-reported larger numerical test counts lack an attached replayable receipt and are not used as evidence here. The uploaded checker is the current evidence.

## G. Discovery graph and integration
Problem: unify generation, extraction and quantum observation beyond affine uniform laws.
Representation: compatible classical records and cq cuts, fixed generating latent.
Mechanism: conditional entropy chain rule + data-processing loss; reoptimization is separated.
Operator: split an observation into a paid coordinate and residual record, refine latent ensembles.
Construction: nonnegative R and Delta, exact nonlinear zero-gap family.
Certificate: analytic cut-by-cut proof plus bounded numerical falsification.
Limitation: no target-blind necessary/sufficient computational matching, unrestricted instruments, general locality cost, or basis-independent scalar entanglement identity for mixed states.
Transfer: v5 §8.1 immediately after paired code theorem, cross-reference §3.1 and Theorem 3.4; keep Theorem 4.5 two-basis balance distinct. Next decisive task: independent proof review and exact characterization of zero deficits via support/conditional-state sufficiency; check compatibility and phase assumptions explicitly. Do not reopen the active Generation and Extraction certification lane or promote this to a publication without owner authorization.
