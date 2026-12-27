# Proof Passport — Operational Quantum ANOVA IV

**Version:** 4.0.0, 11 November 2026  
**Claim status:** Manuscript theorem + two independent code implementations, **not** independently refereed / Lean-certified / novelty-cleared.  
**Significance status:** Exponential relative advantage in squared-loss Bayes gain; efficient entangling measurement. No gap in binary Helstrom discrimination; no absolute-risk/sample-complexity separation asserted.

## Objective

Go beyond v3.1 decomposition to a sharp measurement-resource theorem connecting classical product interactions, geometric quantum spectral visibility, and optimal joint-versus-separable measurement costs.

## Feasible set and scope

Independent finite classical inputs; locally prepared product quantum states; real centered one-coordinate functions; scalar product target; one quantum register per input; arbitrary finite-dimensional local Hilbert spaces; squared-error Bayes loss. Restriction: arbitrary separable POVM (superset of LOCC). Witness: faithful qubit averages, and either full-rank or pure product local conditional states.

## Statement, mechanism, and certificate

A. `SEP_TENSOR`: `G_SEP*(prod_i f_i) = prod_i G_i*`. Key identity: for all positive local effects F, `(Tr A_i F)^2/(Tr b_i F) <= Tr(L_i b_i L_i F)`, from positivity of `(L_i-tI)b_i(L_i-tI)`; multiply over positive product effects, refine sums by scalar Cauchy. Achieved by product local Personick projective measurements.

B. `COLL_QUBIT`: For binary signs encoded as `[p,±a;±a,q]`, global gain `2a^(2n) sum_{k=0}^n binom(n,k)/(p^(n-k)q^k+p^kq^(n-k))`; attained by the GHZ basis (n−1 CNOTs, one Hadamard). Exact 2-qubit rational gain pair `1/16` vs `16/175`.

C. `EXP_RATE`: Exact `R_n = (2 sqrt(pq))^(−n) E_{K~Bin(n,1/2)} sech((K−n/2)log(p/q))`. For fixed p!=q, logarithmic exponent equals `log(1/(2sqrt(pq)))` and prefactor is parity-dependent `Theta(1/sqrt(n))` with explicit summation constant. For `a=sqrt(pq)`, local gain decays as `c^(2n)` and global gain as `Theta(c^n/sqrt(n))`.

D. `LOSS_DEPENDENCE`: Global Helstrom success on the same state ensemble equals local success `1/2*(1+(2a)^n)`; no collective classification advantage. The separation is specific to squared-error posterior prediction.

E. `SPECTRAL_TRANSFER`: Existing geometric-Petz interaction energy `epsilon=(2a^2/sqrt(pq))^n`; global operational SLD energy is exactly `epsilon * E[sech((K−n/2)log(p/q))]`, giving the v3.1 spectral upper bound the correct exponential rate.

## Independent audit design

The exact rational checker (`checker_exact.py`) uses positive fractions and computes the global expression two ways: diagonal Lyapunov entries and **physically normalized GHZ Born probabilities**, enumerated by complementary bit pairs. The separate adversarial checker (`checker_adversarial.py`) constructs independent conditional density matrices, computes optimal global SLD measurements by eigen-decomposition, evaluates every gain directly from Born-rule probabilities, and samples 900 randomized separable POVMs. These two checkers were independently implemented but **not run by a separate human reviewer**. The universal SEP certificate is analytic; finite testing is not a proof.

## Strongest adjacent sources checked

- Fung–Chau 2008 (`arxiv:0808.2701`): local sufficient for **Shannon mutual information about the full independent label vector**, not target-specific parity Bayes MSE. Verified from exact Section II and Theorem 1 language.
- Guță–Butucea 2010 (`arxiv:1004.2452`) and Tsang 2022 (`PhysRevA.105.042213`): antecedent geometric/projection and Bayesian estimator mechanisms.
- Croke–Barnett 2017 (`PhysRevA.95.012337`): product-state measurement nonlocality; not the sharp loss-dependent rate here.
- Ha–Kim 2025/2026 (`arxiv:2512.15095`): recent separable-state quantum data hiding.
- Qingtian Miao, **submitted Nov 10 2026**, (`arxiv:2611.14295`): lattice-graph entangling-readout advantage for distant-spin parity classification; differs in source correlations and task loss. Direct comparison necessary.
- arXiv:2610.38922 (Oct 2026): adaptive local vs nonadaptive global quantum-learning separation, distinct model.

## Fail-fast adversarial tests and stop rule

1. Find any SEP POVM that beats the product Personick gain — **fatal counterexample** to A. Randomized search found none; analytic PSD dual proof rules these out in stated scope.
2. Check exact two-qubit full-rank positivity and compare direct Born readout — **fatal counterexample** to B on failure. Both calculations match exactly.
3. Check subexponential correction to the exponent (CLT normalization) — **fatal** if mismatched. Binomial exact check and rigorous dominated-convergence proof agree.
4. Search for a pre-2026 statement of exactly the same SEP product-target Bayesian-gain tensorization and exponential pure-qubit exponent — **novelty demotion**, not mathematical invalidation. Targeted searches did not locate it; global originality is still open.
5. Require independent human quantum-information review and complete reproducibility before any publication claim. Do not submit or update public site absent explicit authorization.

## Limits and next cheap decisive experiment

Most important unresolved gate is external originality, not a numerical optimization. Cheapest decisive independent test: ask a quantum estimation specialist to derive (3) from general measured chi-square tensorization theory, or supply a published proposition already giving (3); if found, recast the contribution as an explicit sharp exponent and loss-dependence example. The quantitative ratio is relative gain; since both gains vanish for fixed p!=q and n→∞, do not promote to a fixed-accuracy, constant-risk or copy-complexity separation.
