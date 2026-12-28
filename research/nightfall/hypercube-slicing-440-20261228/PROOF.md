# Exact partial hypercube slicing by five planes in dimension seven

**Results as of 28 December 2026:** All 228 orientation cases have independently verified DRAT certificates. Each of their canonical CNF hashes was matched against a fresh regeneration; the archive union has zero duplicates and no missing classes. The exact result is a computer-assisted theorem based on the cited smaller-cube bounds, pending external review.

Define S(n,m) to be the largest number of edges of {-1,+1}^n whose endpoints are strictly on opposite sides of at least one of m affine hyperplanes. Theorem: S(7,5)=440. This is a partial-coverage quantity in the additional discussion of Tao row [110a](https://teorth.github.io/optimizationproblems/constants/110a.html), not the primary minimum number of planes for full coverage. The primary row's prior proof and attribution are unchanged.

## Lower bound (published construction)

[Soiffer et al., Table 1, arXiv:2602.16807v2](https://arxiv.org/pdf/2602.16807v2) provide a 440-edge witness. With vertices x∈{-1,+1}^7 use the five rows below and the common affine threshold 1/2. All evaluations of 2a·x−1 are odd integers, so none is zero:

```
-9 -9 -9  11 15  7   3
-9 -9 -9 -32  8  9   7
-9 -9 -9  10  9  7  27
-9 -9 -9  25  7 12 -19
-9 -9 -9 -12  2  9 -24
```

The 448 edges are checked directly by exact integer signs; 440 are crossed. The construction is Soiffer et al.'s, not ours.

## Upper bound (new deficit-sensitive reduction)

Suppose five affine forms cross at least 441 distinct edges, hence at most seven missed edges. By shifting each affine constant by a sufficiently small generic nonzero amount, retain every strict crossing and avoid vertex evaluations equal to zero. Choose arbitrary orientations of any zero coefficients. Reflect coordinates and negate whole forms if desired; both operations preserve strict crossing counts. Each oriented form is increasing weakly on the binary cube.

1. **Orientation quotient.** Each of seven columns is a five-bit sign vector modulo complement, hence one of 16 types. Form negations act by translations on this 4-dimensional quotient; form permutations act by S5. Coordinate permutations leave only multisets of seven types. The resulting 1920-element affine action has 228 orbits. Independent Burnside DP counts 437760 fixed multisets summed over all group elements, divided by 1920. An independently implemented generator BFS covers all binom(22,7)=170544 multisets and exactly the same 228 least representatives as the certificate generator. See independent_orbit_check.py and log. This does not assume the correctness of the original prefix classification.
2. **Sign flags.** For each form h use S(h,y) for the sign of its affine evaluation at coordinate-reflected vertex y (true means strictly positive). Monotonicity clauses demand S(h,y)⇒S(h,y+e_i) along each increasing edge. For each magnitude pair i,j choose a comparison bit, with ties broken by one fixed total ordering; the parallel-square implication follows from nonnegative weight comparison. Exclude each of the two cyclic orientations on every triple. All these constraints hold for an actual affine cover, even if weights coincide or vanish.
3. **Exact missed-edge flags.** Let W(h,e) be equivalent to negative oriented lower endpoint and positive upper endpoint. Let E_e be true iff all five W(h,e) are false. The clauses implement both directions, and a sequential counter enforces at most seven E flags. This does not encode merely a selected subset of misses. For n=7, all 228 CNFs have 69,762 clauses, 32,812 variables.
4. **Deficit-sensitive faces.** The published [Emamy-Khansary–Ziegler, 2001](https://dmtcs.episciences.org/articles/2296/download#page=3) gives S(5,4)=78 and S(6,4)≤187. A 5-face has 80 edges and a 6-facet 192. For any face with fewer than 2 or 5 misses respectively, every one of the five rows must cross some edge of that face: otherwise four planes would cover more than the preceding bounds. In the row orientation that implies a negative minimum and a positive maximum at the two corners. An escape bit B_F implies that the face has at least its deficit number of E flags; both endpoint constraints for every row are gated by B_F. (This is a sufficient allowance for an escape, not an equivalence with any row failing to cut.) Choose B_F=true exactly when the number of misses is at least its deficit, so every actual cover has a satisfying assignment to the face conditions. The conditional counter is legal because its auxiliary variables are fresh and each counter clause is disjoined with ¬B_F.

Thus any genuine cover of ≥441 edges would produce a satisfying assignment to at least one of the 228 finite CNFs. The converse is not required: the CNFs are necessary-condition relaxations, not complete affine realizability tests.

## Verification protocol

The generator robust_exact.py uses python-sat 1.9.dev28 and sequential cardinality counters. The t=8 control pins signs and miss flags from the published 440-edge witness and is SAT; t=6,7 uniform negative controls UNSAT. Each of the 228 t=7 DRAT objects passed DRAT-trim against its exact CNF, with both the input and proof SHA-256 recorded. A fresh final reconstruction matched every archived CNF hash. The checker is pinned to https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985. Any final-case native Kissat proof uses the same exact DIMACS CNF and is checked by the same separate verifier. No floating-point LP/MILP or coefficient bound enters the certificate argument. The proof is computer-assisted, not a Lean formalization. The 221 CaDiCaL and seven standalone Kissat certificates are preserved in 15 individually hash-identified archives (4,291,733,974 bytes). The compact companion package includes exact orientation coverage, raw checker logs for the seven native cases, proof hash receipts, source generator, and a one-at-a-time replay driver. The finalized coverage log reports 228/228, no duplicates, no missing classes. Independent external review remains pending.

## Conclusion

All 228 necessary-condition CNFs are independently checked UNSAT, so the proposed cover of at least 441 edges cannot exist. The exact integer witness covers 440 edges. Consequently S(7,5)=440. This does not alter the primary full-cover minimum or its authorship.
