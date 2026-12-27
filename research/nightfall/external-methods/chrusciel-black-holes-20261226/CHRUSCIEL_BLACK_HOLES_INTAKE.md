# Geometry of Black Holes — research intake and independent horizon test

**NIGHTFALL Research | External mathematical source intake | 26 December 2026**

## Provenance and audit boundary

Piotr T. Chruściel, *Geometry of Black Holes*, University of Vienna teaching manuscript, revised July 2018, title-page date 15 August 2018. [Author-hosted primary PDF](https://homepage.univie.ac.at/piotr.chrusciel/teaching/Black%20Holes/BlackHolesVienna.pdf). 350 PDF pages, 7,184,152 bytes; SHA-256 `50cd4aa99775ea841b1cca1c721e71624f1c62bf5402bf8fe3212daeab4a94ef`. Retrieved 26 December 2026 local time (27 December UTC). Printed Arabic page 1 corresponds to PDF physical page 9 (front matter precedes it). The file is a historical teaching manuscript, not a presumed current edition. The hash pins this specific source; the third-party PDF is not included in the NIGHTFALL archive. This note is an original targeted interpretation, not a complete referee report of all 350 pages or a claim of new results by the source's author.

## Primary-source index (printed pages)

| Location | Relevant mathematical result |
|---|---|
| §1.2, pp.9–36 | Schwarzschild curvature (1.2.6); EF and Kruskal extensions; horizon-regular Painlevé–Gullstrand chart (1.2.34). Theorem 1.2.10 cites Sbierski's continuous-metric inextendibility result for Kruskal. |
| §1.3, pp.37–54 | Killing horizons; surface gravity and twist, Theorems 1.3.13–14; degenerate horizon geometry, Theorems 1.3.19–20, with compactness, static/axial and vacuum hypotheses. |
| §1.4, pp.55–60 | Example 1.4.1: Kruskal versus time-oriented RP³ geon. Theorem 1.4.4: analytic immersion continuation, simply connected source and timelike s-complete target. Corollary 1.4.7: uniqueness in the corresponding simply connected analytic s-complete extension class. |
| §§1.5–1.8; Chs.2–3 | Reissner–Nordström, Kerr, Majumdar–Papapetrou, cosmological variants, black rings and Kaluza–Klein examples. |
| §4.7, pp.162–192 | Definition 4.7.1: timelike projection and lifting on an open submersion region. |
| §4.8, pp.193–200 | Cauchy horizons and Taub–NUT extension alternatives. |
| §5.2, pp.205–212 | Non-Scri alternatives; Theorems 5.2.2–3 require global hyperbolicity, null convergence, null-convex timelike boundaries, and spherical sections for simple connectedness. |
| §6, pp.213–224 | Robinson–Trautman evolution; Theorem 6.1.2 demonstrates regularity-dependent extension existence/nonuniqueness. |
| Appendix A.19, pp.292–299 | Lovelock classification, Theorems A.19.1, A.19.5; only the sufficiency direction proved here. |

One editorial caution: the extracted text of (1.3.36) appears to give equality where the preceding argument uses the usual dominant-energy nonnegativity inequality. Do not treat that glyph as an independent premise; consult the correct condition and original cited theorem if using it formally.

## Independent exact calculation: the same spatial record can hide black-hole mass

This worked example connects the source's Schwarzschild chart to NIGHTFALL's distinction between an instantaneous spatial record and a graph-response record. It is a calculation in classical vacuum GR, not a novel Schwarzschild solution or a derivation of a positive quantum state.

Set units \(G=c=1\), mass \(M>0\), areal radius \(r>0\), \(F=1-2M/r\), and \(v=\sqrt{2M/r}\). Starting in the static Schwarzschild exterior with

\[
g=-F\,dt^2+F^{-1}dr^2+r^2d\Omega^2,
\]

make the ingoing time change \(dt=dT-vF^{-1}dr\). Substitution gives

\[
g=-F\,dT^2+2v\,dT\,dr+dr^2+r^2d\Omega^2.
\]

The radial-time determinant is exactly \(-1\), even at \(r=2M\); angular polar-coordinate degeneracy is unrelated to the horizon. The positive constant-\(T\) induced spatial form is

\[
q_0=dr^2+r^2d\Omega^2,
\]

independent of mass. Thus, among this family of records with identical coordinates and the same open radius region in different metrics, intrinsic spatial length data on this graph alone cannot distinguish \(M\). This is an exact fiber collision in the sense of conditional determination. It does not say that full initial canonical data are identical: the embedding/momentum data differ.

At a fixed event choose radial graph slope \(a=\partial_rT\) while keeping the reading at that event fixed. For the radial graph tangent \(a\partial_T+\partial_r\), the squared length is

\[
q(a)=1+2va-Fa^2.
\]

Spacelike graphs exist for sufficiently small real \(a\). Their three responses at \(0,+a,-a\), \(a\ne0\), recover the coefficients exactly:

\[
g_{Tr}=\frac{q(a)-q(-a)}{4a},\qquad
g_{TT}=\frac{q(a)+q(-a)-2q(0)}{2a^2},\qquad g_{rr}=q(0).
\]

Within this specified family the first formula gives the exact mass reconstruction

\[
\boxed{M=\frac r2\left(\frac{q(a)-q(-a)}{4a}\right)^2.}
\]

The areal radius is intrinsically determined by the symmetry sphere area \(4\pi r^2\); its use presupposes the spherical ansatz. The three readings invert a quadratic polynomial, not a universal minimal three-measurement theorem for arbitrary gravitational experiments. With the known ingoing branch and exact mass ansatz fewer independent real data may suffice. Likewise this is not the flagship's mixed-order bracket measurement, which compares schedules and recovers a bracket; it is a concrete fixed-event graph-tilt illustration of the same geometric coefficient mechanism.

At the horizon \(F=0\), \(v=1\), and \(q(a)=1+2a\). Thus the horizon is locally regular despite the vanishing norm of the stationary field \(\partial_T\) at fixed \(r\). But those coordinate lines are not physical timelike material observers across the horizon. To avoid confusing a coordinate time with dynamical material time, introduce a comoving label

\[
\rho=T+\frac{2r^{3/2}}{3\sqrt{2M}},\qquad
r=\left(\frac32\sqrt{2M}(\rho-T)\right)^{2/3}.
\]

Then \(dr=v(d\rho-dT)\), so

\[
g=-dT^2+\frac{2M}{r}d\rho^2+r^2d\Omega^2.
\]

Here \(\partial_T\) at fixed \(\rho\) is unit timelike and geodesic (constant \(g_{TT}=-1\), zero mixed coefficients). Its integral curves are ingoing freefall histories with proper time \(T\). A radial graph at fixed event with \(a=\partial_\rho T\) has squared radial length \(2M/r-a^2\). In particular at \(r=2M\) it remains spacelike for \(|a|<1\), and its quadratic slope coefficient recovers \(g_{TT}=-1\), not zero. The stationary Killing vector in the comoving chart is instead \(K=\partial_T+\partial_\rho\), with norm \(-F\). This explicitly separates a Killing horizon from failure of proper clock transport. It also separates the geometric proper-time chart of *test observers* from NIGHTFALL's backreacting Einstein–Euler material clocks: nonzero reference-fluid stress is not present in this vacuum example.

The independent script computes the full Ricci tensor of the PG metric, the Schwarzschild curvature invariant using the diagonal chart, and horizon surface gravity via \(\nabla_KK=\kappa K\). All pass exactly: \(\operatorname{Ric}=0\), \(R_{abcd}R^{abcd}=48M^2/r^6\), \(\kappa=1/(4M)\) for the asymptotically normalized Killing field. At the horizon the invariant is \(3/(4M^4)\); at \(r\to0\) it diverges. No comparison is made between values at fixed \(r\) across charts with mismatched material labels.

## Integration with the flagship: three distinct levels

1. **What graph observations determine.** The calculation gives a concrete example of loss under projection and recovery upon expanding the record. A conformal or projected diagram can preserve a specified causal relation without retaining metric coefficients, curvature, stress or all event histories. Thus a causal diagram and the full physical record are not interchangeable. The projection/lift requirements in Definition 4.7.1 are a useful comparison with the flagship's quotient and determination framework, but are a different specific construction.
2. **What local consistency does not determine.** A compatible local metric reconstructed from graph tilts does not determine the maximal global spacetime, topology, extension class, or causal relation to a future infinity. Analytic extension uniqueness is obtained only within the source's explicit hypotheses; an open exterior has inequivalent extensions. Cauchy-horizon and Robinson–Trautman examples distinguish maximal globally hyperbolic evolution, extension beyond a horizon, and regularity of a candidate extension. This directly supports retaining the flagship's path-class, fixed-event-component, local-flow and regularity assumptions, rather than extrapolating flat clock curvature to global uniqueness. Likewise the operational question whether remote observers can exchange signals need not be settled by a single local length measurement.
3. **Which field equations are selected.** In four spacetime dimensions the Lovelock Lagrangian family reduces, at the level of metric equations, to the volume and Einstein contributions; the critical-degree curvature term has no bulk metric variation. In higher dimensions additional Lovelock tensors may survive. This is a classical comparison point for the flagship's Hamiltonian rigidity: the latter uses a different route, namely assumptions on local canonical densities, their clock brackets and independent matter variations. It should not be represented as having derived Lovelock's broader classification, nor should Lovelock be cited as establishing the flagship's converse without matching hypotheses. In particular matter derivatives, metric-matter coupling and extra fields can change the class of allowed laws.

**Scope:** None of these classical geometry results proves numerical positive continuum quantum gravity, a quantum clock representation, or a unique material reference-fluid model. The exact vacuum example is useful as a consistency and observability benchmark for the *classical* conditional-realism analysis, especially its insistence on continuation and the distinction between coordinate singularity and finite geometric observables.

## Replay

Run `python3 schwarzschild_check.py` (SymPy 1.14.0). It needs no PDF, network, or random inputs. See `schwarzschild_check.log` and `receipt.json`. The file `source.pdf` is temporary consultation material only and is not part of the proposed research intake or checker package.
