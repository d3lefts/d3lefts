# v2.2 source and proof expansion

Base: v2.1 source from db0d168c42a40076bfb784e383dbb16b8569df0e, digest 2b8cb6a574e6c4f1738305f7f7a9555bf264f597a873ce980adaef4ac2d651ae. v2.2 TeX digest e7746a36d579902339e34a661624345e3b9864c7b1bb58f6af1d7f1d72e82e40. Prior sources preserved; no rebuilt PDF claimed.

- Proposition 19.1: completed lower bound h_B using an active coordinate of nonzero C and normalization by a minimum-weight logical representative. Also made the parity generation lower and upper bounds explicit. The statement is unchanged.
- Theorem 16.2: distinguished recovering a pinched task output from UDA of the pinched state itself.
- Remark 18.3: normalized projection only when M epsilon < 1; otherwise any code-space state satisfies the vacuous distance bound.
- Example 9.6: explicitly length n >= 2 for the dual generation weight 2.
- Added typed endpoints for Theorem 11.5's pairwise third-level modular arithmetic and Proposition 19.1's linear normalization mechanism. The first handles the full exponent with inactive terms, not just a single phase witness. The second uses an actual linear map and proves generation, not only an inequality assuming generation. Both remain pending replay and semantic mapping.

- Failed 25-endpoint replay 48710506657 stopped on ClosureStatements.lean:21:23 unknown identifier i. Parenthesized the finite-sum summand, and preemptively parenthesized the phase expansion summand and supplied the additive-monoid instance on phaseExponent. No intended statement change; new source hashes recorded. All 25 earlier source modules through ApplicationProof replayed successfully. Prior successful 19-endpoint receipt preserved.
