# Inverse-window obstruction for the optimal smoothed prime error

**NIGHTFALL Research, 30 December 2026 UTC.** This substantially
strengthens the earlier residue/zero-count lower bound using the
exact trivial-zero terms and a prime spike. The proof is conditional
on RH for general smooth f, as is the exact variational theorem in
OPTIMAL_PRIME_ENVELOPE.md. For weighted-even smoothings it also
follows directly from the envelope hypothesis without assuming RH
globally (see below). No global priority or Lean certification of the
analytic derivation is claimed.

Let f be a nonzero nonnegative C_c^infinity smoothing, supported
in [A,B] of width d=B-A, 0<d<=1/1000, and set

    g(u)=e^(u/2)f(u), M0=F(1/2)=integral g(u)du>0,
    F(s)=integral e^(su)f(u)du,
    P_f(t)=sum_p log(p) f(log p-t).

An eventual upper envelope has the form

    P_f(t) <= F(1)e^t+C e^(t/2)+K.

Here C is a normalization-sensitive constant, so the theorem is
stated for C/M0. Let a=log(7)/sqrt(7). Then

    C/M0 >= a*coth(a)/d - 4.                                (1)

The leading coefficient a*coth(a) = 1.174127963097609... is the
exact solution of the auxiliary two-channel minimax problem below.
This is a necessary bound, not an assertion that the exact optimal
prime constant attains it.

For support radius delta=10^-4, d<=2*delta=1/5000, so (1) yields

    C/F(1/2) > 5866,

certified using FLINT ball arithmetic. This replaces the earlier
>31 bound and strengthens the asymptotic necessary growth from
sqrt(log(1/delta)) to inverse width:

    liminf_{delta->0} delta*C_delta/F_delta(1/2)
      >= (a*coth(a))/2 = 0.587063981548804...

## 1. Transfer from a finite location to the asymptotic optimum

Under RH, define the real uniformly convergent zero sum

    G(t)=sum_gamma m_gamma F(1/2+i gamma)e^(i gamma t).

Our preceding variational theorem proves
C >= -G(t) - M0/2 for EVERY real t, even at small t:
the normalized large-t prime sum is -G(t)-M0/2+o(1), and
the continuous almost-periodic G revisits any finite phase value
arbitrarily late. In particular

    C/M0 >= -G(t)/M0 - 1/2.                                 (2)

This step is why a finite prime-free interval has a rigorous
consequence for an eventual asymptotic upper bound. It does not
assert that the eventual inequality itself is valid at small t.

The exact smooth von Mangoldt explicit formula for t+A>0 is

    sum_n Lambda(n) f(log n-t)
      = F(1)e^t - e^(t/2)G(t)
        - integral f(u)/(e^(2(t+u))-1)du.

It follows either by Mellin contour shift or by smoothing the
classical explicit formula for psi(x) with its exact trivial-zero
term -1/2 log(1-x^-2). See [Connes–Marcolli, Noncommutative Geometry,
Quantum Fields and Motives, counting primes and zeta](https://www.math.fsu.edu/~marcolli/bookweb.pdf#page=322).
The absolute convergence of the smooth zero sum follows from
rapid vertical decay and Riemann–von Mangoldt counting.

Rearranging and dividing by e^(t/2) M0 gives

    -G(t)/M0
      = [e^(-t/2)/M0] sum_n Lambda(n) f(log n-t)
        + E_{u~g/M0}[k(t+u)],

where the exact kernel is

    k(w) = e^(-w/2)/(e^(2w)-1) - e^(w/2),  w>0.             (3)

## 2. Both edges of the prime-free interval

Take t -> -A from above. For t+B<log 2, the entire prime-power
sum is zero (all arguments t+u lie in (0,log 2)). Hence (2)-(3)
give a lower bound with the expected value of k(u-A).

To use the other edge, reflect the weighted smoothing g:
g#(u)=g(-u), f#(u)=e^(-u/2)g(-u). Its transform on the
critical line is conjugate, and G#(-t)=G(t). Therefore the
same variational bound (2) holds for G#; no envelope for f#
is being assumed separately. Apply the same argument at the
opposite edge to get the expected value of k(B-u).

For 0<w<=d, a direct elementary estimate is

    k(w) >= 1/(2w) - 5/4 - 1/(1-d/2).                      (4)

Indeed exp(x)<=1/(1-x) for 0<x<1, so
1/(exp(2w)-1)>=1/(2w)-1; multiply by exp(-w/2)>=1-w/2
and bound exp(w/2)<=1/(1-d/2). Taking the edge limits is valid
by dominated/monotone convergence; the smooth compact g
vanishes at each endpoint. Equivalently apply (4) with
d+epsilon and let epsilon decrease to 0.

Let h(s)=d*g(A+ds)/M0 (s in [0,1]), so h>=0, integral h=1,
and h vanishes at endpoints. Averaging the two edge lower
bounds and using (2), define W(s)=1/[4s(1-s)]:

    d*C/M0 >= integral_0^1 W(s)h(s)ds
               - d*(7/4+1/(1-d/2)).                      (5)

In particular the edge argument alone yields an inverse-width
scale regardless of any zero nonresonance.

## 3. The arithmetic spike at prime 7

Choose u* where g is maximal, and t=log 7-u*, so 7 is in the
smoothed prime-power sum. The whole support then lies at
positive log arguments, so (3) applies. Its summation term
is at least

    [e^(-t/2)/M0] log(7) f(u*) = a*g(u*)/M0.

The trivial-zero part of k is nonnegative, and
the negative exponential contribution is no worse than
-sqrt(7)e^(d/2). Thus for L=||h||_infty,

    d*C/M0 >= a L - d*(sqrt(7)e^(d/2)+1/2).               (6)

For d<=1/1000 both error factors in (5),(6) are <4.
For example e^(d/2)<=1/(1-d/2), sqrt(7)<3 and
1/(1-d/2)<=2000/1999, making the inequality explicit.

## 4. Exact bathtub minimax

Since h has integral 1, L>=1, and the smooth endpoint condition
forces L>1. Fix any density with amplitude bound L.
The increasing-away-from-center potential W is minimized by
the centered saturated interval density h*=L on the interval
I=[(1-1/L)/2,(1+1/L)/2], zero outside. To see this, let
c=W at either boundary of I. Pointwise
(W-c)(h-h*)>=0: on I both differences are nonpositive,
outside both are nonnegative. Since their masses agree,
integrating proves the asserted minimum. The centered
indicator need not be smooth; the bound applies to every
admissible smooth h.

Direct integration gives

    integral W h >= L/2 * log((L+1)/(L-1))
                  = L*atanh(1/L).

The function L*atanh(1/L) decreases on L>1 (the power
series for atanh(x)/x has nonnegative coefficients and
is strictly increasing on 0<x<1), while aL increases.
They meet uniquely at L=coth(a), making the exact minimax

    inf_{L>1} max{L*atanh(1/L), aL} = a*coth(a).

Combining (5)-(6) proves (1). This minimax optimum is a
lower bound for the original unrestricted prime-envelope
constant, not a construction showing equality for it.

## 5. Scope without assuming global RH for weighted-even profiles

The earlier positive Laplace-transform proof shows an envelope
forces F(rho)=0 at every zero of zeta with Re(rho)>1/2.
When g is even, F(s)=F(1-s), so all noncritical zeros on the
other side are killed as well by the functional equation.
For smooth f the exact explicit formula therefore contains
only critical-line nontrivial zero terms with nonzero
coefficients, and the same almost-periodicity argument,
prime-square subtraction, finite interval and spike proof
apply. Consequently (1) follows from the actual envelope
hypothesis alone for such profiles, without a separate
global RH hypothesis.

## 6. What is and is not established

This is a much stronger lower obstruction on an admissible
upper error constant. Under RH, the triangle-bound upper for
a fixed scaled smooth shape is O(d^-1 log(1/d)), from rapid
transform decay and zero counting. The logarithmic factor
between this upper scale and the inverse-width lower remains
open for arbitrary actual phases; no uniform upper and no
sharp global constant are claimed. The previous exact
variational theorem supplies the framework for optimizing it.
The GLN existence proof discards finite cutoff parameters;
a separate norm-only correspondence and quantitative upper
construction would be required to turn the result into a
numerical improvement of that proof's geometry. The profile
obstruction here is a concrete mathematical constraint
on any proposed such construction.

## 7. What the logarithmic gap measures

This lower bound also identifies the qualitative role of actual
zero phase relations. Fix a smooth nonnegative shape h of unit mass
supported in [-1/2,1/2], scale the weighted profile by
g_d(u)=h(u/d)/d, and put f_d(u)=e^(-u/2) g_d(u), so F_d(1/2)=1.
Its critical coefficients are H(d gamma), where
H(v)=integral h(u)e^(ivu)du. By Riemann–von Mangoldt,

    sum_{gamma>0} m_gamma |H(d gamma)|
      ~ [log(1/d)/(2 pi d)] integral_0^infinity |H(v)|dv.

For a direct proof, the scaled zero-counting measures with masses
d/log(1/d) at d gamma converge vaguely on (0,infinity) to
Lebesgue measure divided by 2 pi, by the zero-count asymptotic.
Rapid Fourier decay and the estimate N(T)=O(T log(2+T)) bound
the dyadic tails uniformly; the mass near zero is O(epsilon)
for a fixed cutoff epsilon as d tends to zero. Thus the asymptotic
follows for the continuous function |H|.

The triangle bound from the variational theorem gives the
corresponding upper under RH:

    limsup d*C_*(f_d)/log(1/d)
      <= (1/pi) integral_0^infinity |H(v)|dv.

If the DISTINCT positive zero ordinates are rationally independent,
each finite phase pattern can be approximated arbitrarily well,
and absolute tails vanish. Then the triangle bound is exact and
the limit exists with that same explicit coefficient. Without
that extra conjecture, the inverse-width lower remains valid
and the possible logarithmic gap is a genuine zero-phase
optimization issue, not a loss in merely our proof of transference.
The LI-conditioned equality is stated as a comparison, not a claim
to have proved LI or resolved the unconditional sharp asymptotic.
