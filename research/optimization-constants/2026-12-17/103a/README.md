# 103a | A smaller digit alphabet in Lipkinz's K68 construction

**Proposed:** the saving exponent \(2/1303=4/2606\) is admissible, and
\(C_{103}\ge 4/2605\) as a supremum. This improves the open endpoint \(4/2615\)
of Alex Lipkinz's K68 proof. The previous exact Lean-verifier submission is
\(4000000000000/2615000000000001\), at commit
`c8efbafe67a9ff426328bac7ea72112a1f3505c4`.
The K68 encodings, auxiliary cap, lattice counts and transfer are unchanged.
This is a proof of a new parameter choice and moment inequality, not a new Lean
build. Do not use the conditional K65 modules.

Sources: [K68 pinned proof](https://github.com/pumpkinhe4d/heilbronn-lean/tree/c8efbafe67a9ff426328bac7ea72112a1f3505c4),
[Big O Speedrun verifier #387](https://github.com/bigospeedrun/verifier/issues/387).
K68 builds on Petersen's formalization of the Giraudin composite-modulus
construction, itself building on OpenAI and Blinov's work. See the K68 notice
for provenance. Credit the two-label kernel distinction and retained random
digit conditioning to Lipkinz.

## 1. Sizes

Put \(m=67,k=68,\delta=2/m\), and \(u=3-\delta\). As the base-field prime
\(r\to\infty\), use \(M=r\lceil A r^{u-1}\rceil\) with fixed \(A>0\).
Choose the prime \(b\) in \((B_0,2B_0]\), where \(B_0=C r^2M\) with \(C\)
a sufficiently large fixed integer; take \(B=rb, h=rB^m\),
\(\tau=\lfloor B^m/2\rfloor\). As before, \(r\mid M,\ M<b\) and
the magnitude of the determinant coefficients below the target degree is
at most \(6k^2r^3M\); thus \(B-1>100\cdot6k^2r^3M\) by choice of \(C\).
Consequently the same short-window event \(\mathcal W\) implies repeated labels.

Take \(q\) prime in \((Q,2Q]\) for \(Q=K r^{600}\) with a sufficiently large
fixed integer \(K\). Then \(q>h\) and \(h^2\le q M^m r^3\), since
\(h\asymp r^{401}\) and \(M^m\asymp r^{199}\).
Use one lift, so \(N=hq\asymp r^{1001}\) and \(\tau\asymp r^{400}\).
Both prime choices follow from Bertrand. All implicit constants are uniform
in the prime choices.

## 2. Revised short-window divisor moment

Use the definitions of \(d_r,d_b,D,D^+\) from the source;
\(D^+=\sum_{i=0}^{d_r}\sum_{j=0}^{d_b}r^ib^j\).
The usual joint depth bound given labels and the fixed first column is
\[
 \Pr(d_r\ge i,d_b\ge j)\le
 M^{-2j} r^{-2\max(i-1-j,0)},\quad
 0\le i\le m+1,\ 0\le j\le m.
\]
Indeed, the pivot is a unit at both primes. The bottom entries of the other
two columns are each prescribed modulo \(b^j\); cancelling \(b\)-powers
determines their first \(j\) random digits uniquely modulo \(b\), hence
uniquely in \([0,M)\). At \(r\)-depth \(i>j+1\), each additional power
prescribes one fresh digit modulo \(r\). The digit is uniform modulo \(r\)
because \(r\mid M\). No condition such as \(br/M^2<1\) is needed for this
bound. What changes is how the bound is summed.

**Three equal labels.** For each \(j\), summing over \(i\) with weight \(r^i\)
gives at most \(3 r^{j+1}\); this follows by summing a geometric series on
either side of \(i=j+1\), even if the upper limit is truncated. Hence the
conditional mean of \(D^+\) is
\[
 O\left(r\sum_{j=0}^m (rb/M^2)^j\right)
 =O(r^{1+m\delta})=O(r^3).
\]
The event of three equal independent uniform nonzero labels has probability
\((r^3-1)^{-2}\), giving unconditional contribution \(O(r^{-3})\).

**Exactly two labels equal.** For the two distinct labels \(x,y\), let \(a,e\)
be the top two source entries before the random bottom digit lift. In the
K68 layout the first three base-\(B\) digits of \(a\) are the same at every
nonzero label. The first three digits of \(e\) encode the coordinates of
\((x^{r^2})^{-1}\) by the same fixed convention at every label. Let
\(t\in\{0,1,2\}\) be their first differing coordinate. Then the top minor
\(a(x)e(y)-a(y)e(x)\) is \(B^t\) times a unit at both \(r,b\):
\(a(x)\) is a unit and \(a(y)-a(x)\) is divisible by \(B^3\), whereas the
digit difference at position \(t\) is nonzero of absolute value \(<r<b\).
Thus \(d_r,d_b\le t\), independently of all random digits.

For any of the three choices of repeated pair, the probability of that pair
being equal is \(1/(r^3-1)\). After fixing its label, the condition
\(d_r\ge i,d_b\ge j\) with distinct third label forces agreement of the
first \(d=\max(i,j)\) coordinates, at conditional cost at most
\(r^{3-d}/(r^3-1)\). The map \(x\mapsto(x^{r^2})^{-1}\) permutes the
nonzero labels, and a specified prefix of \(d\) coordinates has at most
\(r^{3-d}\) preimages. Combining this with just the \(M^{-2j}\) part of the
joint depth bound, the contribution per \(i,j\le2\) and choice of repeated
pair is
\[
 O(r^{-3}) r^{i-\max(i,j)}(b/M^2)^j=O(r^{-3}).
\]
Here \(b/M^2=O(r^{-1+\delta})\), so every term is bounded. This is valid
even after dropping the extra short-window condition to upper-bound
probability. There are only nine terms per repeated-pair choice.

On three distinct labels \(\mathcal W\) is impossible. Therefore
\(\mathbb E[D^+1_{\mathcal W}]=O(r^{-3})\), just as K68 requires, though the
numerical constant 33 in the pinned proof is replaced by a fixed constant.

## 3. Transfer

The K68 restricted normal-score, random digit prefix, and label-charge
bounds retain their hypotheses: \(q>h\), \(M<b\), independent uniform
digits, and \(h^2\le q M^m r^3\). In particular the same top minor yields
the required \(r^3\)-divisibility of the exceptional coefficient when exactly
two labels coincide. The original average normal-score contribution
remains \(O(r^{-3})\). Together with Section 2 this gives the same triple
bound \(O(h\log^2(2N)/(N^3r^3))\). The unchanged pair bound is
\(O(1/(q^2 M^m))\) by recovering the effective digit prefix for a fixed
projection.

For any fixed \(0\le\gamma<1\), take
\(n_0=\lfloor r^\gamma\sqrt{N^3/\tau}\rfloor\).
The expected bad triple count divided by \(n_0\) is
\(O((\log r)^2r^{2\gamma-2})\). The square of the analogous normalized
pair count is \(O(r^{2\gamma+1} h^2/(qM^{2m}))=O(r^{2\gamma-195})\).
Thus the K68 deletion gives at least \(n_0\) distinct projections with
area \(\gg r^{2\gamma}/n_0^2\). Since \(n_0\asymp r^{2603/2+\gamma}\),
the same Bertrand interpolation gives the saving
\(4\gamma/(2603+2\gamma)\) for all sufficiently large sizes. For
\(\gamma=2603/2604\) this equals \(4/2606=2/1303\). Sending
\(\gamma\) to 1 from below gives the supremum bound \(4/2605\), not an
endpoint admissibility claim.

## Replay and review status

Run `python3 check_scales.py` for the exact exponent, budget and rational
comparison checks. The argument for the modified divisor moment is above;
the script does not prove the inherited K68 counting theorems.
Run `python3 independent_budget.py` for a separate integer audit of all 4,692 depth pairs. AI-assisted. No new Lean replay or outside review.

Devin Wright (NIGHTFALL) personally reviewed the result, references and supporting material. AI assisted with the work. Independent third-party replay is welcome.
