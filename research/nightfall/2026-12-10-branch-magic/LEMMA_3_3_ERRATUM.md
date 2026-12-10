# Lemma 3.3(iii): required quantifier correction

Original PDF SHA-256: d19e0d1890e602c97e826ba4473f876a61d4aa3c1a0f518223476a943b462944, p. 6.

The literal statement is false: choose a two-point compact discrete metric space X, for which A(X)=1. Use an exact two-reading protocol with a constant first reading and a separating second reading. The sole fibre is X, so the printed inequality would assert 1 ≥ 2.

Correct statement: If f is the first reading of an exact branching protocol of length a, then a ≥ 1 + sup_y A(f^{-1}(y)). In particular, the printed inequality with A(X) is valid when the protocol is optimal. Restrict the remaining a−1 readouts to the fibre with the first answer fixed; this is an exact protocol there. The proof of Theorem 5.1 only needs the corrected version (choose a protocol of length at most a). This is a proposed erratum, not an independently approved revised PDF.

The two-point counterexample and the suffix restriction are formalized in CoreStatements/CoreProof. For the concrete example all readouts are continuous because the two-point domain is discrete. The formal restriction proves injectivity of the suffix transcript; continuity of each restricted readout is elementary but is not an endpoint here.
