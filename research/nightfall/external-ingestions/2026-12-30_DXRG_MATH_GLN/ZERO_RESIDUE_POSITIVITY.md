# From smoothed prime error to simultaneous constraints on zeta zeros

**NIGHTFALL Research, 30 December 2026 UTC.** This note develops the
classical one-dimensional Mellin consequence of the separated Weil
estimate. The mathematical arguments are supplied in full; this note is
not yet Lean-certified, and no priority claim is made. It uses classical
Euler product, meromorphic continuation, nonvanishing on Re(s)=1 and
zero counting; see the [NIST DLMF, §§25.2, 25.5, 25.10](https://dlmf.nist.gov/25.10).
The method is positive Laplace transforms / Landau / positive-definite
residues. The quantitative condition that must still be instantiated
from GLN is an upper prime-error envelope for a norm-only smoothing;
the more general idelic profile requires a separate correspondence.

## 1. One envelope certifies a finite RH height

Let f:R→R be nonzero, continuous, nonnegative and compactly supported
in [-delta,delta], with delta>0. Write

    F(s) = integral_R e^(su) f(u) du,
    P_f(t) = sum_p (log p) f(log p - t).

Suppose there exist real C, K and T>=0 such that eventually

    P_f(t) <= F(1)e^t + C e^(t/2) + K,     t>=T.            (E)

Set S(t)=F(1)e^t+C e^(t/2)+K-P_f(t) >= 0 on [T,infinity).
Because f>=0, S has at most exponential growth; its Laplace transform
L(s)=integral_T^infty S(t)e^(-st) dt converges for Re(s)>1.

Let P(s)=sum_p(log p)p^(-s), initially on Re(s)>1. Compact support
and the substitution u=log p-t give the exact identity

    L(s) = F(1)e^(-(s-1)T)/(s-1)
         + C e^(-(s-1/2)T)/(s-1/2)
         + K e^(-sT)/s - F(s)P(s) + E_0(s),                (1)

where E_0 is entire: truncating t below T affects only finitely
many primes and finite integration intervals. The Euler product gives

    P(s) = -zeta'(s)/zeta(s) - sum_{k>=2}P(ks).             (2)

For Re(s)>1/2 the sum in (2) is locally uniformly absolutely convergent.
The real zeta function has no zero on (0,1): the alternating eta
series is strictly positive there, and zeta(s)=eta(s)/(1-2^(1-s)).
For real s>1 it is positive. At s=1, the residue of P is 1,
and the main-term pole in (1) cancels exactly. Thus (1) is
holomorphic near every real s>1/2.

For completeness, nonnegativity of S proves that L converges
throughout Re(s)>1/2. If its real abscissa of convergence b>1/2,
(1) is holomorphic on a disk around b. Choose real sigma_0>b
sufficiently close that the Taylor disk at sigma_0 reaches a
real sigma_0-r<b. Derivative coefficients at sigma_0 are
(-1)^k integral t^k S(t)e^(-sigma_0 t) dt. At sigma_0-r all
Taylor terms are nonnegative. Tonelli's theorem identifies
their finite sum with integral S(t)e^(-(sigma_0-r)t) dt,
contradicting the definition of b. This is the positive
Laplace-transform version of Landau's lemma. Therefore L is
holomorphic on Re(s)>1/2.

If rho=beta+i gamma is a zeta zero with beta>1/2, (2) has a simple
pole at rho with residue -m(rho), and (1) can be holomorphic only
if F(rho)=0. But

    Re F(beta+i gamma)
      = integral e^(beta u) f(u) cos(gamma u) du > 0

if |gamma| delta < pi/2. Hence there are no such zeroes. The
functional equation reflects the other half of the critical strip,
so (E) alone certifies RH for every |gamma| < pi/(2 delta).
The known global RH would of course already imply this; the point is
the explicit *single-envelope* finite-height criterion.

## 2. Exact boundary residues and positive-semidefinite constraints

Near Re(s)=1/2 separate k=2 in (2), then apply (2) at 2s. The terms
involving P(ks), k>=3, and P(2ks), k>=2, are holomorphic locally
for Re(s)>1/3. Thus near the critical line

    P(s) = -zeta'(s)/zeta(s) + zeta'(2s)/zeta(2s) + H(s),

with H holomorphic. As zeta(1/2) is nonzero, P(s) has residue
-1/2 at s=1/2, due exactly to the prime-square term. At
rho=1/2+i gamma (gamma !=0), classical nonvanishing of zeta on
Re(s)=1 ensures the second logarithmic derivative is regular.
Hence the residue of P at rho is -m(rho), interpreted as zero at
a nonzero point with no zero. Equation (1) gives

    B := Res_{s=1/2} L(s) = C + F(1/2)/2;
    R(gamma) := Res_{s=1/2+i gamma} L(s)
              = m(1/2+i gamma) F(1/2+i gamma), gamma !=0.
    R(0)=B.

For sigma>1/2 and arbitrary real frequencies a_0,...,a_k,
the Hermitian matrix with entries

    (sigma-1/2) L(sigma+i(a_i-a_j))

is positive semidefinite: its quadratic form is the integral
of the nonnegative product (sigma-1/2) S(t)e^(-sigma t)
times |sum_j c_j e^(i a_j t)|^2. Let sigma decrease to 1/2.
Each matrix entry tends to its computed residue. Positivity is
closed under finite matrix entrywise limits, proving

    [ R(a_i-a_j) ]_{i,j=0}^k >= 0.                           (PSD)

In particular B>=0 and a 2x2 minor implies

    m(rho) |F(rho)| <= C + F(1/2)/2.                         (M)

This is a joint constraint on genuine zeta-zero multiplicities,
not just a single bound on a prime sum.

When gamma_1,...,gamma_k are distinct positive critical zero
ordinates and no positive pairwise difference is itself a critical
zero ordinate, take a_0=0 and a_j=gamma_j. The PSD block matrix is
diagonal B on the leaves and has star edges m(rho_j)F(rho_j).
For B>0 the Schur complement implies

    sum_j m(rho_j)^2 |F(rho_j)|^2 <= B^2.                    (S)

When B=0, each offdiagonal entry is zero by 2x2 minors, so (S) also
holds. For 0<=gamma_j delta<pi/2, F(1/2)>0 and

    |F(1/2+i gamma_j)| >= F(1/2) cos(gamma_j delta)>0.

Therefore

    C/F(1/2) >= sqrt(sum_j m(rho_j)^2 cos^2(gamma_j delta)) - 1/2.  (L)

The corresponding simplicity criterion, conditional on an actual
upper C, is C/F(1/2)+1/2 < 2 cos(T_0 delta) for a target height
T_0 delta<pi/2: all zeros below T_0 are on the line and have
multiplicity one. No numerical C satisfying that criterion is
claimed here.

## 3. Exact finite lower bound for the first 1,000 zeros

We independently ran python-flint 0.8.0 / FLINT 3.3.1 at 128 bits,
obtaining rigorous consecutive zero intervals, independently checking
the zero count at a boundary between zeros 1000 and 1001, and
comparing every positive pairwise difference against the enclosing
neighboring intervals of the complete prefix. This is a finite
nonresonance certificate, not an assumption of linear independence.

For delta=1/10000 the exact rational lower bound on the sum in (L)
using integer upper ordinates n_j, cos(x)>=1-x^2/2, and multiplicities
at least 1, is

    sum_{j<=1000} (1 - (n_j/10000)^2/2)^2
      = 310089635001911069 / 312500000000000
      > (63/2)^2.

Consequently any (E) for these compact smoothings must satisfy

    C/F(1/2) > 31.

The positive difference minimum gap is greater than 3.85e-6 in
the independently isolated intervals (499,500 pairs). The final
zero is near 1419.42248 and the exact count below 1420 is 1000.
See the exact replay `zero-gap.py`, log and interval manifest
`zeros-1000.json` (Python FLINT uses rigorous ball arithmetic; the
FLINT isolation and zero-count methods are documented at
https://flintlib.org/doc/acb_dirichlet/zeta-zeros.html).
This establishes a necessary lower bound on the best error
constant, not an explicit attained upper bound.

## 4. Asymptotic obstruction for narrowing the smoothing window

Let delta tend to zero and consider any family of nonnegative compact
smoothings f_delta with an eventual envelope (E) and C_delta.
Let gamma_* be the first positive zero ordinate and fix w<gamma_*.
Choose T_delta=1/(delta log(1/delta)), so T_delta tends to infinity,
delta T_delta tends to 0, and log T_delta ~ log(1/delta).

By section 1, all zeros below T_delta lie on the critical line
once delta is small enough, regardless of whether global RH
is assumed. The classical Riemann–von Mangoldt formula, counting
multiplicities, gives N(T) ~ (T/(2pi)) log T. Divide [0,T_delta]
into ceil(T_delta/w) disjoint intervals of width at most w.
At least one contains at least N(T_delta)/ceil(T_delta/w)
zeros counted with multiplicity. Across the DISTINCT ordinates
in that interval every positive pairwise difference is below
gamma_* and hence cannot be a zero ordinate. Apply (L); sum
of the squared multiplicities is at least the total multiplicity.

Since cos(delta T_delta) tends to 1, this proves

    liminf_{delta→0} [ C_delta / (F_delta(1/2) sqrt(log(1/delta))) ]
       >= sqrt(w / (2pi)).

Send w upward to gamma_* to obtain the sharp coefficient for this
particular interval-pigeonhole argument:

    liminf_{delta→0} C_delta/(F_delta(1/2) sqrt(log(1/delta)))
       >= sqrt(gamma_* / (2pi)).

No asymptotic linear independence or nonresonance hypothesis is
used. This is a lower bound required of every such narrowing
family; it is not a proof that this asymptotic rate is optimal.

## What this means for GLN

The independently checked GLN root proof includes near_kronecker,
bounded expansion and product formula as actual proof-value
dependencies. Our separate Weil-constant refinement yields a
parameterized upper error witness in terms of geometric, weighted
orbit, and sparse-prime costs. The Mellin/PSD result places
necessary finite and asymptotic lower bounds on any claimed
upper witness after the norm-only correspondence is established.
It supplies a test for further quantitative work and conditional
zero-multiplicity conclusions without pretending the transference
improvement alone supplies effective C, D, Q or R.
