# Reverse Brunn–Minkowski below 1.93 by weighted convex lifts
NIGHTFALL research note · 18 December 2026 · author-side verification

For the centrally symmetric class in [Tao 70a](https://teorth.github.io/optimizationproblems/constants/70a.html), we prove
$$C_{70}\le \sqrt{17/8}\,\exp(31/100-1/34)<1.93.$$
The expression is approximately 1.92991148. This improves the 2.0722 candidate of [PR #771](https://github.com/teorth/optimizationproblems/pull/771) by more than 0.1422 (6.86%). The headline proof does not rely on Du's slicing certificate, or on the provisional strong slicing theorem.

## 1. A second-moment lemma

Suppose a probability density \(F\) has compact convex support \(S\), is positive in its interior, and \(F^{1/M}\) is concave on the interior, with \(M>0\). Set \(\kappa_n=|B_2^n|\) and \(R=(|S|/\kappa_n)^{1/n}\). Then
$$\int |x|^2 F(x)\,dx\ \ge\
R^2\,\frac{n(n+1)}{(n+M+1)(n+M+2)}. \tag{1}$$
Here the moment is about the stated origin. Of all sets of a given volume, the ball about the origin minimizes the integral of \(|x|^2\), as follows by comparing the differences on either side of its boundary. Applying this to the superlevel sets and integrating in the level gives
\(\int |x|^2F(x)\,dx\ge\int |x|^2F^*(x)\,dx\), where \(F^*(x)=g(|x|)^M\) is the symmetric decreasing rearrangement.

The volume-equivalent radius of \(\{F^{1/M}>t\}\) is concave and nonincreasing in \(t\) on its nonempty range, by the inclusion of convex combinations of the level sets and Brunn–Minkowski. Swapping the coordinates of its hypograph shows \(g\) is concave. Assigning the endpoint value \(g(R)=0\) if necessary preserves concavity. Therefore \(g(r)/(1-r/R)\) is nondecreasing for \(r<R\). Compare with the equal-mass density \(H(x)=c(1-|x|/R)^M\) on the ball. The difference \(F^*-H\) has at most one crossing from negative to positive and has integral zero. Subtracting the squared crossing radius from the moment integrand gives \(\int |x|^2(F^*-H)\,dx\ge0\). The moment of \(H\) is \(R^2 B(n+2,M+1)/B(n,M+1)\), proving (1). For the equal-mass cone comparison at \(M=n\), cf. [Du, §5](https://github.com/math-optimization-problems/c70a-reverse-brunn-minkowski-constant/blob/5004c630b6cd9e295fd4143d9893ddca570caa29/PROOF.md).

## 2. Weighted lift and all-volume-ratios transfer

For a convex body \(K\), write \(L_K=\det(\operatorname{Cov}(\mathrm{Unif}(K)))^{1/(2n)}/|K|^{1/n}\).
Center two full-dimensional bodies and put each in volume-preserving isotropic position. We denote their positioned copies still by \(K,L\); their covariances are \(A^2I,B^2I\) with \(A=|K|^{1/n}L_K,\ B=|L|^{1/n}L_L\). Translations do not affect the sum volume. At the end, undoing the second position gives a single map on the first body, of determinant \(1\).

Use independent laws with densities proportional to \((1-\|x\|_K)^p\) and \((1-\|y\|_L)^q\) on the two bodies, where \(p,q\ge1\) are integers and the norms denote gauges of the centered bodies. These are the marginals of uniform distributions on
$$
 \{(x,z):\|x\|_K+|z|\le1,\ z\in\mathbb R^p\},
 \qquad
 \{(y,w):\|y\|_L+|w|\le1,\ w\in\mathbb R^q\}.
$$
Thus the sum \(Z\) is a linear image of uniform measure on the convex product of these lifts. Its support is \(K+L\), and its fiber dimension is \(M=n+p+q\). Fubini gives the density as a fixed multiple of fiber volume; interior fibers have positive volume. After identifying fibers by translation in the kernel, Brunn–Minkowski in dimension \(M\) gives the requisite concave \(1/M\) power.

Each tilted law is centered since it mixes uniform laws of homothetic copies of its centered body. Volume and squared-moment integrals on \(rK\) scale as \(r^n,r^{n+2}\). Differentiating those scalings and integrating the radial weights gives
$$
 \frac{\mathbb E_p |X|^2}{\mathbb E_0|X|^2}
 = \frac{B(n+2,p+1)}{B(n,p+1)}
   \frac{B(n,1)}{B(n+2,1)}
 =\frac{(n+1)(n+2)}{(n+p+1)(n+p+2)} .
$$
By independence, the second moments add. Apply (1) and rearrange:
$$
\frac{|K+L|^{2/n}}{\kappa_n^{2/n}(n+2)}
 \le (2n+p+q+1)(2n+p+q+2)
 \left[\frac{A^2}{(n+p+1)(n+p+2)}
       +\frac{B^2}{(n+q+1)(n+q+2)}\right].
$$
Let \(p/N\to A^{2/3}\) and \(q/N\to B^{2/3}\) as \(N\to\infty\); the left side does not depend on \(N\). This proves the pair-specific estimate in the original positions, for some \(u\in\mathrm{SL}_n\):
$$ |u(K)+L|^{1/n}\le
\kappa_n^{1/n}\sqrt{n+2}\,(A^{2/3}+B^{2/3})^{3/2}. \tag{2} $$
The concavity of \(t^{2/3}\) gives \((A^{2/3}+B^{2/3})^{3/2}\le\sqrt2(A+B)\). Gaussian maximum entropy for the uniform law on the unit ball of covariance \(I/(n+2)\) gives \(\kappa_n^{1/n}\sqrt{n+2}\le\sqrt{2\pi e}\). Hence for a class-wide isotropic bound \(L_*\),
$$ C_{\rm RBM}\le \sqrt{4\pi e}\,L_*. \tag{3} $$
The map is chosen before the tilt weights and works simultaneously for every positive pair of dilations. Symmetry is not needed for this transfer. For \(m\) bodies the same argument has fiber dimension \((m-1)n+\sum_i p_i\), giving \((\sum_i A_i^{2/3})^{3/2}\) in place of the last factor in (2), and coefficient \(\sqrt{2\pi e\,m}\,L_*\) against the sum of the volume roots.

## 3. Explicit even slicing input via a fixed polynomial test

Use the Brenier normalization, transport identity and approximation in [Kipp–Milman, arXiv:2611.41211v1, Lemma 2.1, (2.8), Appendix A](https://arxiv.org/html/2611.41211v1). For a regular even log-concave law \(\mu\), normalize \(T\), the Gaussian transport to \(\mu\), so \(\mathbb E \tau=I\) for \(\tau=dT\succ0\); the map \(T\) is odd. All expectations below are under the standard Gaussian. Let \(v=n^{-1}\mathbb E\|\tau-I\|_{\rm HS}^2\), and take the fixed tests
$$h(r)=\log r+2r,\qquad f_0(r)=1+2r+\tfrac43r^2.$$
This is in the test-function framework of Kipp–Milman and Du. It does not use Du's chosen parameters or numerical feasibility certificate.

The identity is \(I-\mathscr L\tau=P+Q\), with \(P\succeq0\) and
\(Q_{ij}=\operatorname{tr}(\tau^{-1}\partial_i\tau\,\tau^{-1}\partial_j\tau)\);
the Dirichlet form of \(\mathscr L\) has coefficient \(\tau^{-1}\).
Test against \(f_0(\tau)\succ0\), integrate by parts and discard the \(P\) term:
$$
\mathbb E\operatorname{tr}f_0(\tau)\ge
\mathbb E\sum_{ijk}
\left(\frac{f_0(r_k)}{r_i r_j}+\frac{f_0[r_i,r_j]}{r_k}\right)C_{ijk}^2 . \tag{4}
$$
Here \(r_i\) are the pointwise eigenvalues, \(C_{ijk}=\partial_k\tau_{ij}\) in an orthonormal eigenbasis is the symmetric third derivative tensor, and the square bracket in the numerator denotes a divided difference. The first summand comes from \(Q\), the second from the Dirichlet form and the spectral derivative formula. The cutoff argument of Kipp–Milman Appendix A.1 applies as for their quadratic test, since \(f_0,f_0'\) are bounded on the regularized spectral interval and \(\nabla\tau\) is square integrable.

For \(a,r,s>0\), put \(x=(rs)^{-1/2}\). The coefficient in (4) is
$$x^2+2(ax^2+a^{-1})+\tfrac43(a^2x^2+(r+s)/a)\ \ge\
x^2+4x+4=(x+2)^2.$$
The middle term uses $ax^2+a^{-1}\ge2x$. The last bound uses AM–GM on \(a^2/(rs),(r+s)/(2a),(r+s)/(2a)\), whose product is at least \(1\).
Also \(0<h[r,s]\le x+2\): for the log divided difference write \(r=\sqrt{rs}\,e^t,\ s=\sqrt{rs}\,e^{-t}\) and use \(|\sinh t|\ge |t|\), including the continuous extension. By the spectral derivative formula, (4) bounds \(\mathbb E|\nabla h(\tau)|^2\). The field \(h(\tau)\) is even. Gaussian Poincaré with its even constant \(1/2\) yields
$$n^{-1}\mathbb E\|h(\tau)-\mathbb E h(\tau)\|_{\rm HS}^2
\le 13/6+(2/3)v.$$
Use \(r\log r\ge r-1\) and \(\mathbb E(\tau-I)=0\), then Cauchy–Schwarz:
$$-n^{-1}\mathbb E\log\det\tau
 \le n^{-1}\mathbb E\operatorname{tr}[(\tau-I)\log\tau]
 \le \sqrt{v(13/6+(2/3)v)}-2v.$$
As in Kipp–Milman §4.1, \(T(z)-z\) is odd and orthogonal to linear Gaussian modes, so
\(n^{-1}\mathbb E|T(Z)-Z|^2\le v/3\). Consequently
\(n^{-1}\log\det\operatorname{Cov}(\mu)\le \log(1+v/3)\) by the trace bound and AM–GM. The transport change of variables gives
$$
 n^{-1}\mathcal H(\mu)\ge\tfrac12\log(2\pi e)
 - \big[\sqrt{v(13/6+(2/3)v)}-2v+\tfrac12\log(1+v/3)\big],
$$
where \(\mathcal H(\mu)=h_{\rm entropy}(\mu)-\tfrac12\log\det\operatorname{Cov}(\mu)\).

For all \(v\ge0\),
$$\sqrt{v(13/6+(2/3)v)}\le 31/100+(94/51)v.$$
After squaring, the difference is a positive-leading quadratic with discriminant \(-151/127500\); the right side is positive. The log tangent at \(v=3/16\) then bounds the bracket by \(31/100+\tfrac12\log(17/16)-1/34\). The even approximation from Kipp–Milman passes this bound to uniform laws on all centrally symmetric convex bodies, where \(L_K=\exp(-\mathcal H(\mu)/n)\). Combining with (3) gives the claimed \(\sqrt{17/8}\exp(31/100-1/34)<1.93\).

## 4. Verification boundaries

- The headline \(1.93\) uses the Kipp–Milman transport framework and the proof above. It does not depend on Du's even slicing estimate or on the asserted solution of strong slicing.
- If Du's Theorem B1 input \(L_{\rm sym}\le0.2982\) is accepted, (3) yields \(C_{70}<1.743\). This sharper number remains conditional on that input for this handoff. Du's equal-mass cone comparison and transport testing approach are credited above.
- The checkers prove only exact arithmetic (including the strict decimal inequality, beta-moment controls, and invalid tightening tests). The geometric and transport reductions are supplied as a written proof, not a Lean formalization or independent human replay. ChatGPT assisted with deriving and checking the result. No public submission was made.

