# Source notes for the revision

The search on 21 December 2026 covered local determination, stabilizer marginals, quantum information in code subsets, recovery of coherence, stability under marginal errors, entanglement witnesses, concurrence and diagonal phase costs. The list below uses the numbering in the revised PDF. These are points of comparison for specific arguments. They do not establish a first-in-literature claim.

## Closest precedents

- **[8] [Panwar and Chaturvedi, Proposition S19](https://arxiv.org/abs/2611.21546).** Their six-mode photon calculation bounds the population terms of the entanglement fidelity and optimizes the cross term by trace norm duality. In their notation the cross matrix is C/3. Proposition 2 uses the same argument with a physical label and an arbitrary retained region, gives the worst-input statement and then optimizes over regions. The joint determination and recovery orders are separate claims.
- **[14] [Gheorghiu, Looi and Griffiths](https://doi.org/10.1103/PhysRevA.81.032326).** [Theorems 3 and 4 in the preprint](https://arxiv.org/abs/0912.2017) characterize information on subsets in additive graph codes by partially tracing logical operators. Sections 3–5 use a particular off-diagonal logical operator for label encodings. The continuous visibility calculations in Sections 9–10 allow nonstabilizer phases.
- **[16] [Yu, Shi, Chiribella and Zhao, Theorem 1](https://arxiv.org/abs/2604.05508v2).** Their result gives power-law robustness of unique determination in finite dimensions and treats stabilizer robustness. Section 6 gives a direct estimate for this construction from the sums of absolute Fourier coefficients and one visibility parameter. It requires internal determination and positive visibility. The draft does not claim that the fourth-root exponent is sharp.

## Earlier work by the author

- **[4] Branch to Find, Magic to Hide.** Definition 8.3 contains the stabilizer inner minimum. Theorems 10.2 and 10.5 reduce compatible states to a quotient and treat index two. Theorems 13.1, 13.3 and 13.4 contain the 22-site example and local prices. Lemma 14.1, Theorem 14.2 and Corollary 14.3 give the parity mechanism and synchronized construction. The quantity Q in this draft fixes the physical label and the phase, while the earlier quadratic visibility invariant maximizes over forms and labels.
- **[5] The Tensor Code, v1.1.** Theorem 7.13a gives the zero magic gap for intersecting binary codes. The proof in Section 14 of this draft is included as a comparison.
- **[6] A Structural Theory of Optimization and Certification.** The distinction between observations and recovery motivates the comparison. This citation was retained from the original manuscript and no mathematical step depends on it.

For [4] and [5] the comparison uses author-supplied manuscripts identified by hash in RESEARCH.md. A public Zenodo record for [4] could not be confirmed in this review, so the PDF cites the manuscript. The shorter support, the interval of determination orders on that support and the constructive 1/17 asymptotic bound were already in the eight-page input.

## Other sources by claim

| Topic | Source and use |
| --- | --- |
| State determination and detection length | [1] [Shi et al.](https://doi.org/10.1103/PhysRevLett.134.050201) for the two definitions, also available in [the preprint](https://arxiv.org/abs/2401.03367). |
| Generator supports | [2] [Wu et al.](https://doi.org/10.1103/PhysRevA.92.012305) for the stabilizer sufficiency argument. [3] [Van den Nest et al.](https://doi.org/10.1103/PhysRevA.77.012301) for the low-weight subgroup obstruction in graph states. |
| Coherence and fidelity | [7] [Miatto et al.](https://doi.org/10.1103/PhysRevA.92.062331) on restoring coherence by observing part of an environment. [9] [Watrous, Lemma 3.21 and Theorem 3.22](https://doi.org/10.1017/9781316848142) for partial traces and unsquared fidelity. [10] [Schumacher](https://doi.org/10.1103/PhysRevA.54.2614) for entanglement fidelity. |
| Erasure correction | [11] [Knill and Laflamme, Theorem 3.2](https://doi.org/10.1103/PhysRevA.55.900) and [12] [Bény and Oreshkov](https://doi.org/10.1103/PhysRevLett.104.120501) for exact correction and the complementary channel viewpoint. |
| Threshold terminology | [13] [Cleve, Gottesman and Lo](https://doi.org/10.1103/PhysRevLett.83.648) for reconstruction and privacy requirements. The present Q optimizes a single subset, and a physical label always leaks populations. |
| Stabilizer phases | [15] [Dehaene and De Moor](https://doi.org/10.1103/PhysRevA.68.042318) for quadratic descriptions and character derivatives. |
| Entanglement | [17] [Ma et al., Definition 1](https://doi.org/10.1103/PhysRevA.83.062325) for the convex roof. [18] [Hashemi Rafsanjani et al.](https://doi.org/10.1103/PhysRevA.86.062303) for a different exact formula on physical X matrices. [19] [Gühne and Tóth, Eqs. 70–71](https://doi.org/10.1016/j.physrep.2009.02.004) for fidelity witnesses. |
| Diagonal synthesis | [20] [Amy and Mosca](https://doi.org/10.1109/TIT.2019.2906374) for odd coefficients in the parity representation. The enumerated gate prices here concern the logical diagonal models specified in Section 13. |
