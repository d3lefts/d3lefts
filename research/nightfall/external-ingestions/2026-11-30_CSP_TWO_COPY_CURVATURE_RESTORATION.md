# CSP observability: Ward no-go and exact two-copy restoration
Version 1.0 | 2026-11-30 | Author-side theorem and exact symbolic audit; no independent review.

## Research contract
Objective: validate the proposed physical phase calibration in 24d71f9 without assuming vacuum Einstein equations as a conclusion. Primary source checked this session: Chandrasekaran arXiv:2611.34924v1 https://arxiv.org/html/2611.34924v1, (3.19), (3.24), (4.2d), (4.3), (6.2)–(6.4), (6.9)–(6.15). Existing backreaction literature (e.g. https://arxiv.org/abs/0812.2859) already establishes that curvature and averaging do not commute. No novelty claimed for that observation or for polynomial multi-copy estimation itself. New specific target: exact operational obstruction and optimal copy count for the CSP tracefree Ricci task in a common-metric jet model. Physical threshold: demonstrate access to calibrated metric jets in a specified quantum representation with common relational reference, independent preparation and controlled continuum errors. Stop after proof, exact witness and restoration construction; no compiler work. Independent audit needed: recompute curvature from Christoffels, audit state-affinity argument, inspect actual quantum jet operator domains and dressing.

## A. Exact no-go in the proposed source algebra
The source defines its covariant reduced phase space by Ric=Lambda g in (3.19); null focusing uses Ric(l,l)=0 in (3.24). Its dynamical relation (4.2d) implies S_I(Delta_s I)=1 for every admissible compact interior shift s, and the analogous relative-action identity follows from (4.3). Therefore every state assigns characteristic function 1 to these operators, every phase slope is zero, and every controlled sign-of-shift Bayesian gain is zero. Extra admissible shift directions cannot restore a nonzero distinguishing signal. This does not rule out nontrivial responses to other source deformations, nor invalidate the source's derivation of classical stationarity from its dynamical relation. It does rule out interpreting those same Ward identities as a noncircular independent off-shell diagnostic within the unchanged reduced vacuum algebra. Our earlier rank-completion calculation applies to unconstrained local metric variations, not guaranteed quantum controls.

## B. Exact witness and sharp one-copy obstruction
On a common coordinate domain t>0 consider two distinct nonflat vacuum Kasner metrics g_p=-dt²+sum t^(2p_i) dx_i² and g_q of the same form, p=(2/3,2/3,-1/3), q=(-1/3,2/3,2/3). Each has sum p_i=sum p_i²=1 (likewise q), hence Ric=0. Fix a common synchronous coordinate identification with labeled spatial axes, and t=1. Their convex mean g_lambda=lambda g_p+(1-lambda)g_q is Lorentzian and shares g=diag(-1,1,1,1) at t=1. This is a specified metric averaging convention, not a gauge-independent averaging prescription or a claimed state realization in the source algebra.

Write z=lambda(1-lambda). The mean metric has diagonal spatial coefficients a_i=lambda t^(2p_i)+(1-lambda)t^(2q_i), H_i=a_i'/(2a_i). In Bianchi I, Ric00=-sum(H_i'+H_i²), Ric_ii/a_i=H_i'+H_i sum H_j. At t=1, if m_i=E p_i and v_i=Var(p_i) then H_i=m_i, H_i'=2v_i-m_i. Since sum m=1 and sum(m_i²+v_i)=1, Ric00=-sum v_i, Ric_ii=2v_i, R=3 sum v_i. Here v=(z,0,z), so S=Ric-Rg/4=diag(-z/2,z/2,-3z/2,z/2), ||S||_F²=3z². At lambda=1/2 S=diag(-1,1,-3,1)/8 and ||S||²=3/16, although E S(g)=0.

For any fixed one-copy quantum observable O with finite means on rho_p,rho_q, its expectation on rho_lambda=lambda rho_p+(1-lambda)rho_q is affine in lambda. The same holds for any fixed unitary phase slope when the derivative exists. Thus no such fixed one-copy observable can equal S(g_lambda) for all lambda, assuming the metric assignment is affine at the level of its jets. More generally any vector-valued affine estimator A(lambda) has uniform Frobenius error at least sqrt(3)/8: at endpoints S=0, so ||A(1/2)||<=e; midpoint discrepancy then requires sqrt(3)/4<=2e. Constant A=S(g_1/2)/2 attains this error since z ranges from 0 to 1/4. If exact vacuum endpoint calibration is mandatory, affine slopes must vanish everywhere, and worst error is sqrt(3)/4. This is a lower bound for fixed expectation calibration, NOT a claim that single-copy measurements followed by nonlinear processing of many independently sampled means are impossible.

## C. Constructive restoration, general common-zero-jet model
Fix a common nondegenerate metric g_* at one reference point and a common frame. In that frame the tracefree Ricci components are polynomials of degree at most two in the remaining metric jet: S_a(x,y)=L_a(y)+Q_a(x,x), where x is the vector of first metric derivatives, y the second derivatives, L linear and Q a symmetric bilinear map. This follows by substitution in the Christoffel curvature formula: inverse metric and trace projection are fixed at the point, partial derivative of the inverse is linear in x, and Christoffel products are quadratic in x. Let X_i,Y_j be bounded self-adjoint metric-jet observables on a Hilbert space, with fixed common zero jet g_* as a model assumption. For any state rho define S_a of the mean jet by the polynomial above. Its exact two-copy estimator is the Hermitian operator
 T_a=(1/2)sum_j L_aj(Y_j tensor 1+1 tensor Y_j)
   +sum_ij Q_aij X_i tensor X_j,
 with symmetric real coefficients Q_aij. Product-state factorization on rho tensor rho yields Tr(rho tensor rho T_a)=S_a(Tr rho X,Tr rho Y), even if X_i within one copy do not commute. Independent preparations are required; arbitrary correlated pairs do not suffice. This is a universal sufficient copy count in this bounded model and, on any state family realizing the Kasner witness, one copy is impossible and two are necessary and sufficient for fixed linear expectation calibration. Actual source availability of these operators and preparation is not established. With variable zero jet the inverse metric introduces rational dependence and the universal degree-two claim no longer follows.

Classical common-zero-jet ensemble identity: S(E x,E y)=E S(x,y)-(1/2) E Q(x-x',x-x') for independent copies. Thus for a vacuum ensemble, mean-geometry residual is entirely a covariance contraction. The operator analogue uses symmetrized first-jet covariance C_ij=(1/2)Tr rho(X_i X_j+X_j X_i)-Tr rho X_i Tr rho X_j. The difference between the mean-jet curvature and the one-copy symmetrically quantized polynomial is exactly -sum Q_aij C_ij. This is an algebraic identity, not a claim about renormalized quantum curvature.

In the specific Kasner mixture an abstract commuting two-label model suffices: X_i diagonal with eigenvalues p_i,q_i, D_i=(X_i tensor 1-1 tensor X_i)^2/2, E D_i=v_i. Define S00 probe -sum D_i/4, Sii probe 2D_i-3sum D_j/4, offdiagonals zero. This yields exact midpoint residual and demonstrates the copy restoration without an assumed gravitational quantum implementation.

## D. Operational gain
For T_a or the corresponding P,Q linear combinations of its components, take controlled exp(i t T_a) against its adjoint. With calibrated visibility v in (0,1), the prior exact qubit gain formula applies on rho tensor rho, with slopes equal to mean-jet curvature. With the prior weights 1/15 for the three P diagonals and 2/15 for six remaining P,Q entries, lim G/t²=v²||S||²/15. Kasner example gives v² z²/5, midpoint v²/80; all admissible old Ward-shift probes yield zero instead. This resolves the mathematical calibration in the finite bounded jet model, not the source-specific physical realization. Chandrasekaran already derives a perturbative covariance backreaction law (6.13); our exact fixed-zero-jet result and copy obstruction are complementary, not a replacement for that law.

## E. Reproducible exact check
Executed Python/SymPy in current session; output Ric00=-2z, spatial Ric=(2z,0,2z), scalar=6z, S as above and squared norm 3z². Reproduction:
```python
import sympy as s
l,t=s.symbols('l t', real=True)
p=[s.Rational(2,3),s.Rational(2,3),-s.Rational(1,3)]; q=p[::-1]
a=[l*t**(2*x)+(1-l)*t**(2*y) for x,y in zip(p,q)]
H=[s.diff(x,t)/(2*x) for x in a]
h=[s.simplify(x.subs(t,1)) for x in H]
dh=[s.simplify(s.diff(x,t).subs(t,1)) for x in H]
r0=s.factor(-sum(x+y*y for x,y in zip(dh,h)))
rr=[s.factor(x+y*sum(h)) for x,y in zip(dh,h)]
R=s.factor(-r0+sum(rr))
S=[s.factor(r0+R/4)]+[s.factor(x-R/4) for x in rr]
assert s.simplify(sum(S[1:])-S[0])==0
assert s.simplify(sum(x*x for x in S)-3*l**2*(1-l)**2)==0
assert [x.subs(l,s.Rational(1,2)) for x in S]==[-s.Rational(1,8),s.Rational(1,8),-s.Rational(3,8),s.Rational(1,8)]
```

Discovery graph: constrained algebra -> Ward indistinguishability -> nonlinear projection / loss of second moments -> degree-two observation -> two-copy restoration -> calibrated quantum gain. Transfer: original quadratic observation and two-query fiber work motivate estimation of covariance terms, but their query guarantees require a matching register/source model. Next decisive test: construct actual relational metric-jet readout at fixed common zero jet (or handle variable zero jet via controlled inverse estimates), with source-admissible two-copy independent preparation. Independent review and targeted novelty comparison outstanding. No claim of physical verification, new Einstein derivation, manuscript completion or compiler changes.
