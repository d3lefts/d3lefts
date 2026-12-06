# Quantum approximate-memory converse dependency probe

Status: development experiment, not certified manuscript coverage.

Frozen upstream: LionSR/QICLean, 36d856e816ac258c166efd09b578a605ccdb6648 (Apache-2.0). Upstream uses Lean 4.36.0-rc1; NIGHTFALL remains on Lean 4.36.0-rc2 and its exact Mathlib lock.

Target: Theorem 4.4 quantum random-access bound. Avoid importing full quantum strong subadditivity by telescoping entropy of successive prefix-conditioned ensembles. For each prefix and next independent uniform q-ary symbol, let rho_a be the conditioned average of code states and sigma = (1/q) sum_a rho_a. For its fixed decoding POVM M_a, apply binary measurement data processing to rho_a, sigma and M_a. Convexity of binary relative entropy gives average D(rho_a||sigma) >= D(P(correct)||1/q). The latter is log q - h(error) - error log(q-1). Average over prefixes and apply Jensen once more. The quantum relative entropy average telescopes to S(global average) - average S(code state) <= log dim. This yields the exact manuscript constant, including arbitrary mixed states and no need for SSA. Product encoding localization and conditioning on independent side information and seeds must be formalized separately.

Decisive compatibility experiment: compile actual imported source closure of binaryRelativeEntropy_le_quantumRelativeEntropy under the existing pin. The probe clones immutable source for diagnostic use only; a later actual receipt requires committed, licensed, audited dependency sources, exact theorem types and complete manuscript bridge. No changes to verifier or lock. Failure of the import probe must not be counted as mathematical refutation.
