# v1 continuation — exact PDF bound (source candidates)

PDF SHA-256 independently recovered: 63acf4c6af88667910b842eac50dbaf9c23bd2fcf8e9a2db81f434882312575f.
Parent PR #1301, commit c9ab3a4e952256debbf6d4ba6118d46ab5bc699a, retained intact.

New CausalObservationCap.lean models the actual finite-law event mass and expected
query count, proves the cap-abort bound Q/(m+1), finite union and squared-error
bounds, and the printed joint-tail inequality assuming the actual coupling is
established. No extra hypothesis is being presented as a proof of Theorem 1.2.
Remaining: build cap on actual Schedule and prove same selected histories until
abort, posterior mean on cap leaf, exact per-deadline risk, mixed degree/guarded
construction and exact constants, minimizing Wyner mixture, diminishing
differences, instrument semantics, feedback trajectory and linear-CW lower bound.

This legacy parent stores modules in the common product_space tree. Once
dependencies are reconciled, migrate one transitive import closure (including
certified dependencies) to a single manuscript project. Do not point the
canonical full-manuscript replay unit at this incomplete source.
