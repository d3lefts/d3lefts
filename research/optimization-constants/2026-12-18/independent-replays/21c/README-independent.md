# Independent computational replay of Tao #1095 (21c lower bound only)

Nakul Tiruviluamala's pinned public source:
https://github.com/theslyprofessor/davenport-heilbronn-dbn-c21c/tree/2e53142457cf355e9b6213eca4ea6f1d6449ceaf
Pinned verify_c21c.py SHA-256:
9f967e05cb9b9c8e46c8031e9e57c20d6853a06de22da1e9e1583ead847eb96e.
We reused only the exact decimal time and center and the disk radius from
that source (pinned.json); not its theta table, code, grid, or constants.

## Copyable result
I independently replayed the lower bound in #1095 using a separately written Arb/Acb checker with a different quadrature mesh and fresh analytic error bounds. In the table's time convention, the radius-10^-45 disk at the pinned center stays above the real axis, and the Rouché sides are <6.118e-159 and >3.140e-156. Thus the replay supports the strict lower bound 0.230607361896454609860659507485535027597918436770159633845891, using classical Poisson summation, Rouché's theorem, continuity in time, and the standard real-zero-preserving heat-flow monotonicity. This does not replay an upper bound or the global exclusion of non-real zeros. The independent checker was prepared with AI assistance.

## Replay
Install python-flint==0.9.0, then run python3 -B -W error check.py.
No network is needed for replay. The controls deliberately put the disk
on the real axis, move the real center, and increase time beyond the
local transition; all three fail. This is author-independent interval
arithmetic, not a formal proof in a proof assistant.

## Normalization and theta symmetry
For the primitive character chi with chi(2)=i, the coefficients of
D(s) in Tao's definition are a_n=(0,1,kappa,-kappa,-1) in residue
order 0,1,2,3,4. They are regenerated from the explicit radicals,
not from sampled data. Let T(v)=sum_{n>=1} n a_n exp(-pi n² v/5).
The sine transform b_j=(2/sqrt(5)) sum_{k=1}^2 a_k sin(2pi jk/5)
equals a_j for j=1,2, hence for all residues by oddness.
Indeed if S=sin(2pi/5), Q=sin(4pi/5), then S²+Q²=5/4
and kappa=(sqrt(5)-2S)/(2Q); these follow from the standard
radical formulas for the two positive sines. The two-dimensional
matrix [[S,Q],[Q,-S]] squares to (5/4)I. Thus the finite Fourier
coefficient with positive phase, normalized by sqrt(5), is i a_j.

Poisson summation on each residue class applied to
g_v(x)=x exp(-pi v x²/5), whose negative-phase Fourier transform
is -i(5/v)^(3/2) xi exp(-5pi xi²/v), gives T(v)=v^(-3/2) T(1/v).
So Phi(u)=4 exp(3u) T(exp(4u)) is even. The Mellin integral
integral_0^infty T(v) v^((s+1)/2) dv/v equals the stated C(s)
by the gamma integral for Re(s)>1 and then by continuation.
With s=(1+iz)/2 and v=exp(4u), this is the full-line transform
with kernel Phi(u) exp(izu), equivalently Phi(u) cos(zu).
Multiplication by exp(t u²) solves d_t H_t=-d_z² H_t.
Since d_z=(i/2)d_s, Tao's C_t(s)=exp((t/4)d_s²)C(s);
the bounds here are in t, not in t/4. The even identity extends on
the strip by analytic continuation.

## Independent error certificates
We use the full-line trapezoidal rule (folded by evenness),
h=1/337, U=2, N=32 terms and strip half-width a=1/3. For z or
a disk point as applicable, |Im z|<1 and t<1/4. On either strip
edge w=u±ia, u>=0, ignoring the factor exp(±a Re z), the integrands
for H, H', H'' are bounded by
4 (1+u+u²+a²) exp(4u+u²/4+a) times the theta majorant in the code.
For the first derivative, u+a <= 1+u; for the second, |w|²=u²+a².
The scalar majorant uses sum_{n>=1} n exp(-v n²), where
v=(pi/5)cos(4a)exp(4u), bounded by its first three terms plus a
geometric tail; the ratio at n>=k is at most (1+1/k)exp(-v(2k+1)).
The program integrates this majorant on [0,2] with 80 rectangles
using monotone endpoint bounds on the separate factors. Beyond 2,
the theta bound is <=2 exp(-v), the polynomial factor is <=exp(2u),
and the exponent 6u+u²/4-v has derivative <=-1 (decreasing).
These facts also give the real-axis omitted-grid tail, using
h/(1-exp(-h))<2. The finite-grid theta truncation uses the same
ratio with k=33 and a=0, |u|<=2, factor |u|<=2 for H', and total
mesh weight <=4+h. The looser constant in the code is deliberate.

Poisson summation after shifting the two half-frequency sums gives
a trapezoidal error bounded by 2W exp(481a)/(exp(2pi a/h)-1);
W is the majorant just integrated over both half-lines. In the
exponential representation H=integral exp(tu²)Phi(u)exp(izu)du,
shifting H'' up by a gives the stronger bound W exp(-(Re z)a);
the lower disk endpoint Re z >= x-r is used. Superexponential
theta decay justifies the shifts. Every computed numeric inequality
uses Arb/Acb ball arithmetic. No author-supplied numeric envelope
or table is trusted. We use standard Poisson summation, contour
shifting, the gamma integral, Rouché, and heat-flow monotonicity
as mathematical inputs, with no machine-formal verification of
those theorems.

The strict Rouché inequality compares H_t on the boundary to its
linear term about the center. One zero lies in a disk entirely above
the real axis. The same strict comparison persists for t in an
open neighborhood by joint continuity on the compact boundary;
upward real-rootedness by de Bruijn heat-flow monotonicity then
implies Lambda>t, not merely Lambda>=t. No upper bound is inferred.
