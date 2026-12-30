# A separated-constant smoothed-prime Weil bound in the GLN RH chain

**NIGHTFALL Research, 30 December 2026 UTC.** Analytic derivation from
the actual GLN source at `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474`.
This is a conditional quantitative refinement of a step in the proof of
the Riemann hypothesis, not a stronger assertion about the locations of
zeta zeros or a verified numerical error constant for ordinary primes.

## Exact source correspondence

[Orbits/Integrals.lean, 76–78 and 103–125](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Orbits/Integrals.lean#L76-L125)
contains the pointwise-integration bound and crossing lemma. Write
X=exp(pos z), r=sqrt(X)>0, m=mu^2, f=corr psi (nonnegative),
ell_gamma=pos(tau gamma)>0, u_gamma=(tau gamma)^(j gamma) z^{-1}.
Let C>=0 denote the geometric crossing-loss constant, and D the
height-error constant. We can take D>=0 by increasing it if necessary.
Let S=sum ell_gamma f(u_gamma), W=sum ell_gamma exp(-pos u_gamma),
where sums run over the finite active set f(u_gamma)!=0.

The two source inequalities give, for any h>0 and disjoint supports,

    h S - C f(1) (h^2 + 1/X) W
      <= (1+h)m + D + hX((1+h)m + D h).

This uses exp(pos((tau gamma)^(j gamma))) = X exp(pos u_gamma),
so there is no relaxation to a supremum of the weight.

Divide by h, then set h=1/r. The exact resulting bound is

    S <= m X + m + 2(m+D)r + 2 C f(1) W/r.        (1)

More generally, h=t/r gives the coefficient (t+1/t) multiplying
both (m+D)r and C f(1)W/r. Since t+1/t >= 2, the existing choice of
h=1/r is already optimal in this scalar family. The improvement here
is retaining the constants and the weighted mass W separately.

Suppose the actual active weighted orbit mass is bounded by QX
eventually, and the sparse exceptional-prime contribution is at most
R sqrt(X). Then the same injective prime-to-orbit matching and
sparse-exception decomposition as
[Orbits/WeilInequality.lean 196–207](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Orbits/WeilInequality.lean#L196-L207)
gives the explicit smoothed-prime inequality

    P_f(z) <= m X + m + [2(m+D) + 2 C f(1) Q + R] sqrt(X).    (2)

The same profile assumptions as GLN's IsBump/Weil construction apply;
the new constants refer to its exact local estimates. For direct
comparison with the old proof, if J is the orbit-mass bound from
hasOrbitSumBound_of_isCompact and B bounds exp(-pos u) on the compact
support, then Q = BJ is admissible. Set E=max(3m+2D,2C f(1) B).
The old witness obtained by its absorption steps is E(1+J)+R.
For X>=1, absorbing the additive m into m sqrt(X), our corresponding
witness is

    3m + 2D + 2C f(1) B J + R <= E(1+J)+R.

This is strict when either E>3m+2D or J>0 and E>2C f(1)B,
with other terms fixed. Statement (2) is stronger still for X>1
and m>0 because it retains the finite additive m.

## Weighted cover bound without the leading geometric error constant

The source's orbit-count argument uses an unweighted compact cover
and coarsens its local density constant. Here take a finite cover of
the compact support of f by sets K_j, centers a_j in the flow, and
thresholds eta_j>0 such that f(u a_j^{-1}) >= eta_j for u in K_j.
Such neighborhoods exist by f(1)>0 and continuity. Let
B_j >= sup_{u in K_j} exp(-pos u). Assign each active orbit to one
cover set to make the subfamilies disjoint.

Use source Crossings.le (the original finite witness E suffices)
at z'=a_j z, for which X'=exp(pos a_j)X. On the j-th subfamily,

    (eta_j - E/sqrt(X')) sum ell_gamma
       <= m X' + E sqrt(X').

As X tends to infinity, eta_j - E/sqrt(X') tends to eta_j>0.
The rational inequality therefore gives

    limsup_{X→∞} X^{-1} sum_{gamma in K_j} ell_gamma
       <= m exp(pos a_j)/eta_j.

Multiplying by each B_j and summing proves that for every epsilon>0
the weighted orbit-mass bound Q_epsilon can be taken as

    Q_epsilon = m sum_j B_j exp(pos a_j)/eta_j + epsilon.

This replaces the entire unweighted compact-cover overhead with an
explicit weighted cover functional whose leading term is independent
of E. Combining (1) and the already proved sparse-prime lemma gives
the RH-facing asymptotic upper-error bound

    limsup_{X→∞} (P_f(z)-mX)/sqrt(X)
      <= 2(m+D)
         + 2 C f(1) m sum_j B_j exp(pos a_j)/eta_j
         + R.

Taking the infimum over admissible finite covers is legitimate: the
left side is independent of the cover, and the eventual threshold may
depend on the cover and epsilon. The proof does not assume attainment
of the infimum.

## Scope and further work

This proof preserves the source's source-level sequence from crossing
to orbit sum to smoothed prime sum; it is a separated constant
refinement rather than a change to the square-root exponent, which is
the sharp scale used in the RH argument. The independently certified
4/10 transfer appears in the RH proof-value dependency graph, but
the existential Made/Built route discards its finite cutoff before
these geometric constants are chosen. We have not proved that the
70-to-10 improvement changes C,D,Q,R, and have not instantiated
these constants for the actual Riemann zeta function.

The scalar algebra is checked independently by exact rational tests
in check_weil.py. The full geometric and filter-limsup proof is given
above, not asserted Lean-certified. No priority claim beyond the
precise comparison with the pinned GLN proof is made.
