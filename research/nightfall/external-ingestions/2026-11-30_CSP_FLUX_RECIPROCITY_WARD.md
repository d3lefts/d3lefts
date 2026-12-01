# Volume-preserving flux reciprocity: nine projected Ward constraints for CSP
Version 1.0 | 2026-11-30 | Author-side mathematical derivation and exact internal audit; no external review or novelty certification.

## Contract and source boundary
Objective: obtain the missing corner–quadrilateral compatibility from a physically specified quantum relation rather than stipulating the residuals vanish. Strongest source examined this session: Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, https://arxiv.org/html/2611.34924v1, eqs. (3.2)–(3.8), (3.60), (4.2d,e), (4.3), (6.1)–(6.4). Internal dependencies: CSP v4 corner coefficient; 2026-11-30_CSP_CORNER_QUADRILATERAL_RICCI.md (commit 3c47ceef); four-point expansion note (8509b1ed). External baselines: the classical four-dimensional curvature/Hodge characterization of Einstein metrics, Plebanski first-order gravity, and tracefree metric variation in unimodular gravity (https://doi.org/10.1103/PhysRevD.104.126021); relative S operator formalism Buchholz–Fredenhagen (https://arxiv.org/abs/1902.06062). These are not claimed novel. Novelty candidate is the explicit flux-variation lift, projected Ward-to-CSP identity and sharp frame norm relation as an operational diagnostic. No claim of action-free emergent GR. Significance gate: establish a lawful realization of the nine variations in the reduced boundary algebra with controlled spectral correspondence. Budget/stop: derive pointwise and smeared identities, exact check, identify admissibility gap; no certification workflow. Independent audit: reconstruct Hodge signs, exterior-square lift and independent contraction, and specifically attack admissibility and limit exchange before promotion.

## 1. Curvature–flux reciprocity
At a point of a smooth Lorentzian 4-manifold use an oriented orthonormal frame (u,e1,e2,e3), eta=diag(-1,1,1,1), and ordered bivectors a_i=u∧e_i, b_1=e2∧e3, b_2=e3∧e1, b_3=e1∧e2. Assume torsion-free metric curvature, not Einstein equations. Let K be the symmetric 6x6 curvature bilinear matrix with blocks E,X; X^T,W (here W denotes spatial curvature block). Choose duality matrix H=[0,-I;I,0], H^2=-I; this is the numerical matrix B^I_J=epsilon^I_J of the simple dual tetrad flux in these conventions. Define P=E+W and Q=X-X^T. Let S=Ric-(R/4)g.
Direct signed curvature contraction gives
  S00=tr(P)/2, S_sp=S00 I-P,
  (S01,S02,S03)=(Q23,Q31,Q12).
Indeed Ric00=tr E, Ric_sp=-E+tr(W) I-W, R=2(tr W-tr E). The mixed formula follows from the signed cyclic spatial bivector basis. Consequently
  A := KH-(KH)^T = [Q,-P;P,Q].
Thus symmetry of the dual curvature coefficient (equivalently the standard curvature-operator/Hodge commutation condition) is equivalent to S=0, with no assumption on Weyl.
Moreover the Euclidean component Frobenius norms in this observer frame obey the exact identity
  ||A||_F^2 = 2 ||S||_F^2.
Proof: ||P||_F^2=S00^2+||S_sp||_F^2 since tr S_sp=S00; ||Q||_F^2=2 sum S0i^2. Substitute into the block norm. This is not a Lorentz-invariant positive norm.
CSP connection: C(n)=D(n)+L(n)+L(-n)+(4/3)b(n)=(5/3)n^T P n-tr(P)/3. O(n)=L(n)-L(-n)=-(2/3)(Q23,Q31,Q12)·n. This is the explicit linear map from dual-flux reciprocity to the independently defined corner and distance observables, using the prior classical corner coefficient and four-point/Gauss expansion.

## 2. Constructive 15-to-9 variation reduction, preserving simplicity
Use B^I=(1/2)epsilon^I_{ab} e^a∧e^b in the independent-pair basis; let G_B^{IJ}=(B^I∧B^J)/vol. It is invertible (wedge signature (3,3)). For arbitrary antisymmetric real 6x6 A0, prescribe delta B^I∧B^J=A0_IJ vol. This determines delta B uniquely: delta B=(A0 G_B^{-1}) B. Its first-order change of every wedge product B^I∧B^J is A0_IJ+A0_JI=0, hence it preserves simplicity and the volume. More strongly, N=A0 G_B^{-1} satisfies N G_B+G_B N^T=0, so B_s=exp(sN)B preserves this Gram matrix exactly.
Every such tangent direction has a volume-preserving tetrad lift: the derivative of the exterior-square representation of SL(4,R) on 2-forms lies in so(3,3) and is injective. For a matrix M acting trivially on all elementary e_i∧e_j, every off-diagonal M_ki is zero by choosing j distinct from i,k, and every M_ii+M_jj=0, forcing M=0. Both Lie algebras have dimension 15; conjugating by the invertible duality H therefore gives all N. Exponentiating the unique traceless tetrad generator realizes the prescribed B_s locally with det=1 and unchanged orientation. For a smooth field A0 with compact support, the lift is pointwise linear and smooth; multiplying by a test function preserves compact support. This proof uses no gravitational equations. Six tetrad directions preserve the metric (Lorentz Lie algebra), leaving nine tracefree inverse-metric directions. These are volume-preserving metric deformations, NOT merely volume-preserving spacetime diffeomorphisms.

## 3. Projected action-shift Ward law
Use the source's first-order action (3.2) before eliminating the simplicity multiplier, with Phi symmetric in its independent bivector indices. In the six independent pair convention the B-variation at fixed connection and multiplier, for compact interior support, is
  delta I = (1/(8 pi G_N)) integral sum_I delta B^I ∧ (F_I-2 sum_J Phi_IJ B^J).
Factor 2 accounts for summing both orientations of each antisymmetric pair in the original action. Write F_I=M_IJ B^J at the base field. In the oriented frame above F has coefficient matrix K and B has coefficient matrix H, so M=KH^{-1}=-KH. For delta B^I∧B^J=f A0_IJ vol the multiplier term cancels identically since A0 is antisymmetric:
  8 pi G_N delta I = integral f sum_IJ A0_IJ M_IJ vol.
For A0=E_IJ-E_JI the integrand is M_IJ-M_JI. In particular the six upper-right entries (i,j+3), i<=j, give P_ij; three top-left cyclic pairs (2,3),(3,1),(1,2) give -Q23,-Q31,-Q12. These are exactly nine independent responses, with no full B-field equation imposed. Simplicity is preserved along the tetrad-lifted curve; the first-order variation is identical to the additive B tangent. If varying the torsion-free connection together with the tetrad, the additional connection variation vanishes at the base by D B=0 (kinematic torsion-free assumption).
The dynamical, not causal, source relation (4.2d) sets relative S operator of an interior action shift to identity. Source eq. (6.3) takes its semiclassical derivative to obtain zero action variation. Assume this identity/derivative correspondence applies to the nine compact tangent shifts just constructed (or an admissible equivalent tetrad lift) for every smooth compact smearing f. Then each smeared P_ij and Q_ij vanishes; by the fundamental lemma of variational calculus and smoothness, P=Q=0 pointwise. Therefore the CSP C,O residuals vanish, and trace-free Einstein follows. No classical Einstein equations are an input. The first-order gravitational action is an input, not something derived from abstract algebra. Scalar equation requires an additional trace-sensitive condition; Bianchi makes R constant on connected regions, not necessarily zero or 4 Lambda without that condition.
Quantitative form: if the six independent P entries and three independent Q entries at a point have absolute errors ≤ eps after common normalization, |S00|≤3 eps/2, |S_ii|≤3 eps/2 (since S_ii=(P_jj+P_kk-P_ii)/2), |S_ij|≤eps off diagonal and |S0i|≤eps. The full component max bound 3 eps/2 is sharp: P=eps I, Q=0. This compares normalized Ward responses, not raw corner/distance errors. For finite-support normalized positive smearing, the same bound holds for the average in a chosen smooth frame; local reconstruction needs controlled shrinking supports, semiclassical error and regularity. No finite-hbar uniform localization asserted.

## 4. Decisive failure boundary
Gluing and frame matching alone cannot force the law: any smooth Lorentzian metric has compatible overlap frame transition functions, satisfying the same cocycle and connection-matching relations kinematically. Example metric -dt^2+a^2 dOmega_3^2 has E=X=0, W=k I with k=1/a^2>0; P=kI, Q=0; S00=3k/2, S_sp=(k/2) I; C(n)=2k/3. This is a countermodel to purely geometric matching implying Einstein, not to the full source quantum theory. Diffeomorphism Ward invariance is also insufficient: compact metric Lie derivative integrates to zero off-shell by contracted Bianchi. The relative-S change-of-action relation (4.3) further cautions against assigning dynamics to the abstract unlabelled algebra independently of the choice of action and states.
The source quantizes a reduced phase space after solving gravitational constraints. It derives its semiclassical field equations using the action-shift law, but this note has NOT constructed the nine off-shell B/tetrad shifts as physically admissible operations of that specific reduced boundary algebra. A finite classical tetrad lift does not establish a quantum operator lift. The next mathematical target is the image/rank of the reduced deformation map on this nine-dimensional quotient, using the actual canonical variables and boundary phase constraints. If its rank is <9, the missing directions cannot be recovered from those Ward measurements at a point without other dynamical identities. At a point any symmetric tracefree tensor is realizable as Ricci by the algebraic curvature decomposition and local metric jet; hence full rank is necessary for unrestricted pointwise linear recovery. A source-preserving deformation with sufficient rank and controlled first-order readout would close the remaining interface gap. This is narrower and falsifiable; do not conflate with prior proofs of Einstein from a specified action.

## 5. Exact internal audit
Python/SymPy exact integer/rational check run in the current session: 200 random algebraic curvature tensors (seed 20261130, symmetric E,W and X with trace zero), signed four-index Ricci contraction, 800 directional pairs, block relation and norm identity; 15/15 basis lifts via independent exterior-square derivative and wedge Gram, determinant of the chosen lift matrix 2. Reproducible code follows. Internal cross-check, not nonauthor review.
```python
import sympy as s
from itertools import combinations
from random import Random
I=s.eye(3); Z=s.zeros(3)
H=Z.row_join(-I).col_join(I.row_join(Z))
pairs=[(0,1),(0,2),(0,3),(2,3),(3,1),(1,2)]
rng=Random(20261130)
def sym():
    A=s.Matrix(3,3,[rng.randint(-10,10) for _ in range(9)])
    return A+A.T
for _ in range(200):
    E,W=sym(),sym()
    X=s.Matrix(3,3,[rng.randint(-10,10) for _ in range(9)])
    X[2,2]=-X[0,0]-X[1,1]
    K=E.row_join(X).col_join(X.T.row_join(W))
    def R(a,b,c,d):
        def coord(a,b):
            if a==b:return None,0
            if (a,b) in pairs:return pairs.index((a,b)),1
            return pairs.index((b,a)),-1
        i,p=coord(a,b); j,q=coord(c,d)
        return p*q*K[i,j] if p*q else 0
    ric=s.Matrix(4,4,lambda b,d:sum((-1 if a==0 else 1)*R(a,b,a,d) for a in range(4)))
    eta=s.diag(-1,1,1,1)
    S=ric-s.Rational(1,4)*s.trace(eta*ric)*eta
    P=E+W; Q=X-X.T
    assert P==S[0,0]*I-S[1:4,1:4]
    assert [Q[1,2],Q[2,0],Q[0,1]]==list(S[0,1:4])
    A=K*H-(K*H).T
    assert A==Q.row_join(-P).col_join(P.row_join(Q))
    assert sum(a*a for a in A)==2*sum(a*a for a in S)
    for n in [s.Matrix([1,0,0]),s.Matrix([0,1,0]),s.Matrix([0,0,1]),s.Matrix([s.Rational(3,5),s.Rational(4,5),0])]:
        assert s.Rational(5,3)*(n.T*P*n)[0]-s.trace(P)/3==S[0,0]-s.Rational(5,3)*(n.T*S[1:4,1:4]*n)[0]
        assert -s.Rational(2,3)*(S[0,1:4]*n)[0]==-s.Rational(2,3)*(s.Matrix([[Q[1,2],Q[2,0],Q[0,1]]])*n)[0]
units=[s.eye(4)[:,i] for i in range(4)]
def wedge(a,b):
    return s.Matrix([a[i]*b[j]-a[j]*b[i] for i,j in pairs])
def ext_der(M):
    return s.Matrix.hstack(*[wedge(M*units[i],units[j])+wedge(units[i],M*units[j]) for i,j in pairs])
W0=Z.row_join(I).col_join(I.row_join(Z))
assert H*W0*H.T==-W0
basis4=[]
for i in range(4):
    for j in range(4):
        if i!=j:
            M=s.zeros(4);M[i,j]=1;basis4.append(M)
for i in range(3):
    M=s.zeros(4);M[i,i]=1;M[3,3]=-1;basis4.append(M)
idx=list(combinations(range(6),2))
def deltaA(M):
    return H*ext_der(M).T*W0*H.T
cols=[]
for M in basis4:
    A=deltaA(M)
    assert A+A.T==s.zeros(6)
    cols.append(s.Matrix([A[i,j] for i,j in idx]))
T=s.Matrix.hstack(*cols)
assert T.det()==2
for k in range(15):
    v=s.eye(15)[:,k]
    co=T.inv()*v
    M=sum((coef*m for coef,m in zip(co,basis4)),s.zeros(4))
    A=deltaA(M)
    assert s.trace(M)==0 and [A[i,j] for i,j in idx]==list(v)
print("200 exact curvature cases, 800 directional pairs, 15/15 exact wedge-shift lifts")
```

Discovery graph: oriented dual flux -> volume-preserving exterior-square lift -> antisymmetric action probes -> multiplier cancellation -> projected Schwinger-Dyson/Ward constraint -> dual curvature reciprocity -> tracefree Ricci -> CSP corner/quadrilateral residual. Limit: source-action dependence and reduced-interface admissibility. No manuscript, Lean sources or compiler changed; no publication.
