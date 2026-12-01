# CSP × Nightfall: complementary null interfaces and spectral restoration
Version 1.0 | 2026-11-30 | Author-side algebraic theorem and exact internal check, not independent review.

## Contract and scope
Objective: relate flux Ward constraints to Nightfall's actual original mathematical mechanisms, and isolate the reduced-interface obstruction without assuming Einstein. Baseline: flux reciprocity note a432955b; ASR v4.3 PR #1253 (rank/nullity, actual character projection and graph quotient); primitive projection and tensor fiber PR #1296; Paper IV rank-phase source PR #1224; Paper VII adaptive causal/affine posterior source, current discovery graph; quotient observability note 2026-11-13. Classical prior art: double-null characteristic initial data, Rendall and subsequent treatments https://doi.org/10.1093/IMRN/RNR201 and https://arxiv.org/abs/2205.15267; Sachs data in connection variables https://doi.org/10.1007/JHEP11(2017)205. These are characteristic problems for specified field equations, not evidence of quantum controllability. No novelty claim for linear rank arguments. Significant next threshold: physically realized rank-restoring quantum probes with source-defined controls and observable response. Stop at algebraic rank/reconstruction and minimal restoration; no compiler or manuscript changes.

## Theorem: complementary null restriction and constrained Ward restoration
Let V be the real nine-dimensional space of tracefree symmetric covariant tensors at a Lorentzian 4D point. Use g=diag(-1,1,1,1), k±=u±e_z, and screen e_x,e_y. Consider linear restriction to tangent hyperplanes k±^perp, not yet physical boundary data.

Write c=Sxx,d=Syy,f=Sxy; a±=S(k±,k±); p±=S(k±,e_x); q±=S(k±,e_y). One restriction has rank six, nullity three. The pair is injective: Sxx=c, Syy=d, Sxy=f,
S00=(a++a-)/4+(c+d)/2,
Szz=(a++a-)/4-(c+d)/2,
S0z=(a+-a-)/4,
S0x=(p++p-)/2, Szx=(p+-p-)/2,
S0y=(q++q-)/2, Szy=(q+-q-)/2.
These follow by expansion and S00=Sxx+Syy+Szz. Every nine-tuple is realized. Absolute inverse row sums (00,xx,yy,zz,xy,xz,yz,0x,0y,0z)=(3/2,1,1,3/2,1,1,1,1,1,1/2). Sharp maximum-component error amplification 3/2 for this explicitly normalized readout (k±=u±e_z); attained by a±=c=d=1.

Coordinate-free: for independent covectors alpha,beta a symmetric form vanishing on both ker alpha and ker beta is a multiple of alpha tensor beta + beta tensor alpha. Proof: choose a basis with alpha and beta first two coordinate functionals; vanishing restrictions kill all matrix entries except the mixed 12 entries. If g^{-1}(alpha,beta)≠0, tracefreeness kills that coefficient. In Lorentzian signature independent null covectors have nonzero pairing. Thus the statement generalizes to two distinct null hyperplanes in every Lorentzian dimension >=3, with appropriate dimension counts.

IMPORTANT distinction: unrestricted tensor restriction is NOT the tangent space of null-preserving variations. Holding the two null hypersurface normals fixed imposes h(k±,k±)=0 to first order (by differentiating g^{-1}(alpha,alpha)=0); hence admissible pointwise tracefree variations W_z have dimension seven, not nine. Their two pullbacks have joint rank seven. A single fixed null normal imposes one condition on variations (dimension eight); its restricted readout has rank five, nullity three. The rank-six/nine statement concerns unrestricted readout. Under the nondegenerate Lorentz pairing <S,h>=tr(g^{-1}Sg^{-1}h), W_z annihilator is span{k+_flat⊗k+_flat,k-_flat⊗k-_flat}. In coordinates these invisible tensors have only S00=Szz and S0z possibly nonzero. This follows because those two dyads are tracefree independent Riesz representatives of h(k±,k±) and W_z has codimension two. Therefore even all Ward tests in one fixed double-null interface do NOT imply Einstein.

Minimal restoration: introduce an independently controllable double-null pair with spatial axis e_x. Its tangent space W_x is given by h(u±e_x,u±e_x)=0. The two explicit volume-preserving tangent probes h1 with hyy=-1,hzz=1 and all other entries zero, and h2 with h0z=hz0=1 and all other entries zero, lie in W_x. Against a residual S in W_z annihilator, their Lorentz contractions are Szz and -2S0z. Thus seven independent tests in W_z plus these two tests yield all nine constraints. Two additional scalar linear tests are necessary by rank, sufficient by this construction. This is a pointwise classical off-shell deformation theorem; it does NOT establish simultaneous availability of either family in the reduced quantum algebra, or recover the unconstrained variation directions simply by observing intrinsic null data. Existing constraint reduction can further restrict the physical image.

## Actual portfolio connections
ASR (#1253): restore missing task-relevant spectral coordinates by paying for independent directions, with rank/nullity and exact residual loss. Here the missing quotient has dimension exactly two in a fixed pair's Ward interface, not merely an analogy to spectral recovery; the two additional probe vectors supply a concrete quotient basis. The finite-field ASR theorem, quantitative influence bounds and query budget are not imported into Lorentzian dynamics. The local analogue is a rank-completion problem over R with Lorentz duality.
Paper IV (#1224): separate acquisition of independent linear directions from residual phase distinctions. Here quotient rank is the first stage; independent dynamical Ward response is the second. Phase-packing theorems do not apply without the finite-field powered-linear oracle. Paper III: indistinguishability of different states under incomplete measurement interface and the distinction between adaptive and fixed designs. In this model an adaptive protocol using only W_z cannot distinguish S from S+W_z^ann even with arbitrary noiseless repeats (induction on transcript).
Paper V: spectral tails and multiplicity measure resources after projection; concrete transfer is to build a singular-value or Fisher-information model of accessible Ward responses, not substitute fiber multiplicity for physical error. Paper VI: sufficient representation cost is not intrinsic complexity; a single boundary representation's rank defect is not a no-go for alternative probe families. Paper VII: same-interface causal access and posterior fiber; test whether the second orientation is release-legal/physically available before claiming restoration. Quotient-observability: observations identify cosets of the kernel, with exact intersection law. New primitive-support projection (#1296): remove dependencies without losing evaluations, versus quotient restriction that loses genuine task information; physical lift must distinguish removable redundancy from irrecoverable modes. Both expose why representation fidelity must be checked before norm/complexity estimates.
CSP and ASR are opposite sides of a common research mechanism: CSP projects microscopic information to geometric observables, ASR restores task-relevant distinctions erased by an observational projection. This is a research synthesis, not a new universal theorem.

## Exact audit
Current-session SymPy computation (exact rationals, author-side): single restriction rank 6; pair rank 9, determinant 32 in listed basis; inverse max row sum 3/2 confirmed over 512 sign vectors; fixed-pair tangent dimension and restriction rank 7; Lorentz Ward matrix rank 7, nullspace spanned by the zz and 0z coordinate vectors (with tt determined by trace); two extra probes raise rank to 9. Reproduce:
```python
import sympy as s
from itertools import product
x=s.Matrix(s.symbols('xx yy zz xy xz yz tx ty tz'))
a,b,c,d,e,f,g,h,i=x;t=a+b+c
T=s.Matrix([[t,g,h,i],[g,a,d,e],[h,d,b,f],[i,e,f,c]])
kp=s.Matrix([1,0,0,1]);km=s.Matrix([1,0,0,-1])
ex=s.eye(4)[:,1];ey=s.eye(4)[:,2]
def r(v,w):return (v.T*T*w)[0]
shared=[r(ex,ex),r(ey,ey),r(ex,ey)]
plus=[r(kp,kp),r(kp,ex),r(kp,ey)]
minus=[r(km,km),r(km,ex),r(km,ey)]
A=s.Matrix(shared+plus+minus).jacobian(x);B=A.inv()
full=(B[0,:]+B[1,:]+B[2,:]).col_join(B)
assert A[:6,:].rank()==6 and A.det()==32
assert max(max(map(abs,full*s.Matrix(y))) for y in product([-1,1],repeat=9))==s.Rational(3,2)
K=s.Matrix.hstack(*s.Matrix([plus[0],minus[0]]).jacobian(x).nullspace())
eta=s.diag(-1,1,1,1);basis=[T.diff(z) for z in x]
G=s.Matrix(9,9,lambda i,j:s.trace(eta*basis[i]*eta*basis[j]))
M=K.T*G
v=s.Matrix([0,-1,1,0,0,0,0,0,0])
w=s.Matrix([0,0,0,0,0,0,0,0,1])
assert K.cols==(A*K).rank()==M.rank()==7
assert M.col_join(v.T*G).col_join(w.T*G).rank()==9
```
Independent audit plan: derive annihilator directly from covector restriction, audit gauge vs physical variations and double-null data constraints; compare actual source shift domain to the two test tensors. Neither quantum admissibility nor independent peer review established. The repository note is an author-side checkpoint.
