# NIGHTFALL: 86a Schur–Siegel–Smyth trace upper bound

Provable upper bound `C_86 <= 24157895715742246089401463330329606712859013343360486320291/13380447119118400426570013888100169886806614255136162185216 < 1.805462515616`. The exact candidate is
1.80546251561539305818143867003450900925525813..., improving on Sonny's exact endpoint 1.80546468505607261586071110142171692169371166...
by 0.00000216944067955767927243138720791243845353024417.

The certificate retains all 5,420 knots and 27 auxiliary polynomials.
Only the rational nodal densities and auxiliary weights change. The
search reweighted groups of density hats, added support test points
where candidate positivity failed, and blended trial densities for a
positive margin. The numerical search is not part of the proof.

## Verification

Run `bash replay.sh` with Python 3 + python-flint and a C99 compiler
with GMP and MPFR development headers. The exact Fraction moment
cross-check and both unmodified pinned upstream checkers run offline.
They verify nonnegative density, exact mass/trace/degree ratio,
irreducibility, all 27 positive log-integrals and continuous positivity
on all 5,419 support cells. The option `--beat` checks strict comparison
against Sonny's exact fraction, not just the table's rounded number.
The pack's replay is author-side computation, not Lean or third-party review.

The mathematical transfer uses A. Smith's criterion (Prop. 5.15 and
Theorem 1.5, as documented by [Sonny's original certificate](https://github.com/SonnyChecksIn/sss-trace-upper-bound-86a/tree/074827438efd28333bdb8222b19877f45d008e62)).
Sonny's construction and both verification engines are retained with
his MIT license; see LICENSES for the other upstream attributions.
OpenAI ChatGPT (Dot) assisted with the numerical search, exact
verification and packaging. OpenAI ChatGPT (Work) assisted with replay and submission. Devin Wright (NIGHTFALL) personally reviewed the result and supporting information.
