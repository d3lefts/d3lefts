# GLN intake: finite obstruction → cost → arithmetic realization

NIGHTFALL Research · December 29, 2026. Independent source-level review and new mathematical derivation; not an independent end-to-end Lean build or claim of global priority.

## 1. Custody and proof status

Anonymous [constantterm/gln](https://github.com/constantterm/gln), Apache-2.0, pinned commit [9924a353b78b2920c20fdf585ae0e302d6206451](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), tree 67b01c7c25b2ab0d38bded4db7c131a31dd541ce. README identifies claimed GL_n number-field reciprocity, Ramanujan/Selberg, quarter-eigenvalue algebraicity, Riemann hypotheses, motives and Fontaine–Mazur. Lean toolchain 4.34.1. The pinned `comparator.json` references Challenge → Results.All, enumerates 3,858 distinct names, permits propext, Quot.sound and Classical.choice, and has enable_nanoda=false. We inspected the comparator configuration, Results/Main.lean, Results/Definitions.lean, Results/Beyond.lean and the explicit proof spine below. GitHub returned zero Actions runs, zero check runs for the pinned commit and no releases. A comparator configuration and source theorem alone are not a successful kernel or comparator receipt; the independent MIT report below supplies substantive separate evidence. We did not duplicate its full build. No blanket semantic identification or allegation of proof errors is warranted.

### Independent verification receipt (updated 14:16 UTC)

An important external check was located via [GLN issue #4](https://github.com/constantterm/gln/issues/4). Andrew V. Sutherland's [MIT verification report](https://math.mit.edu/~drew/gln/) (page snapshot 06:34 UTC, Dec 29) reports clean challenge export, nanoda, con-leche and con-leche comparison passes. [The actual comparison log](https://math.mit.edu/~drew/gln/record/check-gln/Results-con-leche-compare/log) reports 2,314,919 solution declarations accepted, 114,378 challenge declarations accepted and 516 challenge axioms justified in verified mode; its named lines include all 29 Results endpoints. The conventional Mathlib root Riemann hypothesis is explicitly the final conjunct of Results.riemann_hypothesis_standard_and_pairs (Challenge.lean line 37637); the comparison log names that theorem and Results.grandRiemann. Pinned [Mathlib definition](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/LSeries/RiemannZeta.lean) indeed describes nontrivial Riemann zeta zeros, not a renamed weak substitute. This is a serious independent proof-checking result for the exact authored target. Broader custom definitions still need semantic scrutiny.

We independently downloaded the pinned repository's raw challenge and configuration, and both byte hashes matched MIT's published values:

- Challenge.lean SHA-256 7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d
- comparator.json SHA-256 ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e
- Retrieved MIT page SHA-256 7cfa169ac92a43e403f2feed979a3bcbf15d118feadf5bd6b38e2dda66fef515
- Retrieved comparison log SHA-256 1fed9414297de8397ece71ae60e18891793f441078638f2a0d7b9f8eedc6cf72

MIT's two-machine isolated export procedure obtained a 12.2 GB compressed / 99.7 GB expanded solution. The successful build removed five documentation/diagnostic commands, reported not to change declarations, and allowed Lean tactic panics to report and continue; the separate verifier then checked the export. It was not a pristine no-warning checkout build. Lean comparator and paranoid were still in progress at the recorded snapshot; con-ron's two attempts reached expression capacity and issued no verdict, not a proof rejection. Our team did not repeat those builds. No need to use the private 1b compute for a duplicate gigantic replay. This update changes GLN's external verification status; it does not independently Lean-certify the NIGHTFALL exponent-15 extension or prove an identification with NIGHTFALL's physical model.

All path links below refer to the same immutable commit.

## 2. The decisive mechanism, not just the headline

The proof route is remarkably aligned with NIGHTFALL's earlier work.

1. [PlanarCrossing/Defs.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/PlanarCrossing/Defs.lean): the crossing tensor T(x0,x1,x2,x3)=1[x0=x2 and x1=x3]. Thin square-network tensors are defined by four boundary Boolean arrays and six hidden bond indices. Bond sizes and allowed span cardinal grow exponentially with k but with restricted exponents. CrossingBuilt demands that, for every positive slack delta and every precision exponent C, all sufficiently large k admit a small family F of thin arrays whose rational near-span contains T. Seed.Claim is its negation. [PlanarCrossing/Main.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/PlanarCrossing/Main.lean) explicitly combines named drawing, compression, circuit, sorting, packing, surface, universal and ribbon-cutting theorems into claim. This is the central nonlocal separation dependency, not a claim we have independently kernel-replayed.
2. [SupportingFunctionalsPrice/MainTheorem.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/MainTheorem.lean): not_affords turns the separation into a strictly positive asymptotic price premium; integer digit expansion and Bohr transference are key. [SupportingFunctionalsPrice/Main.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean) converts the premium into a swap-array lower bound (mixed finite differences telescope; constant gamma^3 log 2 / 72 in the stated theorem). [CostComplexityMeasures/Defs.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/Defs.lean) defines scalar cost governed by monotonicity under permitted left/right operations, triangular inequality on blocks, subadditivity, direct-unit lower bound, scaling and normalized copies; the family enforces product and coefficient-place controls. [CostComplexityMeasures/Main.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/Main.lean) obtains the cost family from Seed.Claim.
3. [Cube/Main.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Cube/Main.lean) obtains first charged-bit models from this cost family. [TensorSubobjectAxioms.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/TensorSubobjectAxioms.lean) encodes support, rank multiplication on disjoint sites, height/degree, exactness and tensor slope laws. This is a construction of an admissible model, not identification of an arbitrary existing NIGHTFALL observation space with that model.
4. [Theta/ThetaCode.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Theta/ThetaCode.lean), [Theta/FaithfulCodes.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Theta/FaithfulCodes.lean), [Defs/Code.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/Code.lean): build uniformly continuous, congruent, finite-height codes and pass to a faithful quotient. The precise symmetry subgroup consists of position-zero translations preserving every translated code value. The closedness is proved using continuity; continuity is obtained earlier by finite rank-distance controls carried through a rescaled ultralimit, not inferred from positivity alone. A compact-complement finite subcover and nonnegative averaged distance preserve separation.
5. [Assembly/CurveTheorems.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Assembly/CurveTheorems.lean) builds section spaces, curves, graphs and local test functions for code limits through Riemann–Roch. [Theta/WeilInequality.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Theta/WeilInequality.lean) converts Weil bump bounds to number-field WeilBound using factorization of idele characters and localized integrals; [Assembly/RiemannHypothesis.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Assembly/RiemannHypothesis.lean) links Seed.claim to charged-bit model instance and Theta.weilBound; [RiemannHypothesisAndCodes.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean) exposes the actual Mathlib RH statement, not merely an aptly named local proposition. Other endpoints in Results/Main.lean include all-fields functoriality, Artin, weights, covers, Hasse–Weil, section and p-curvature assertions. These dependencies are much broader than the reviewed spine.

A single flattening rank is inadequate to certify the crossing obstruction. For N=2^k, the crossing tensor has rank N^2 across both adjacent-pair cuts 01|23 and 03|12. Each thin tensor has rank bounded on the first cut by bc*da*ac*bd and on the second by ab*cd*ac*bd; thus the smaller bound is at most 2^((1+4 delta)k). But a family can mix the two orientations: separate low ranks do not bound a common flattening of an arbitrary sum, much less the GLN near-span that permits nearby integer generators. This is exactly why NIGHTFALL should preserve the joint obstruction and not substitute a convenient one-sided rank test.

## 3. Exact finite recovery layer: projected lattice and report filtration

This extends our [derived arithmetic report model](../derived-determination-20261227/README.md) and [number-field comparison](../arithmetic-determination-number-fields-20261227/README.md). The following elementary proposition is independently proved here, with standard lattice-geometry antecedents; no priority claim to quotient lattices or successive minima (see [Henk et al., notes on lattice-point enumerators](https://www.math.uni-luebeck.de/bey/pub/notes_on_lattice_points_of_zonotopes_and_lattice-face_polytopes__10_BEY_HENK_HENZE_LINKE.pdf)).

Let F be a finite integer-vector dictionary in Z^d, S=span_R F, and take the primitive quotient B:Z^d→Z^r with kernel S∩Z^d (exists because this subgroup is saturated; select an integral quotient basis). Extend B linearly, put P=B([-1,1]^d), and let V_e(F) be GLN's nearSpan_Q e F, i.e. the rational span of integer z with dist_infty(z,S)≤e. Then for e≥0:

    B(V_e(F)) = span_Q( Z^r ∩ e P ),
    V_e(F) = B_Q^{-1}(span_Q(Z^r ∩ eP)).

Proof: if z is near S, Bz is the projection of its bounded error, hence lies in eP. Conversely any y∈Z^r∩eP admits an integral lift z (B is surjective), and eP supplies real u∈[-e,e]^d with Bu=y. Thus z−u lies in S; z is near. The kernel over Q is span_Q F and already belongs to V_e, giving the preimage equality. For arbitrary characteristic-zero K the result base-changes via the Q-span of the integer generators.

Consequences. The finite exact residual obstruction is the quotient by the span of lattice points in the projected box. For rational e, membership can be decided by a bounded enumeration of y and exact linear inequalities Bv=y, |v_i|≤e, followed by exact rational rank and separator tests. With target t∈Q^d, the first radius at which Bt enters the span is attained and rational: on e∈[0,1] there are finitely many possible y, their rational LP distances are attained, and B's standard coordinate columns already span at e=1. A whole-target proof therefore has positive (lattice) certificates and negative (annihilator) certificates; individual ranks are precisely a successive-minimum filtration of P in the quotient lattice. This is the finite analogue of the flagship's protected-answer filtration. Importantly, a short integer annihilator can prove failure but its absence at an arbitrary fixed height is not automatically an exact recovery theorem.

## 4. Stronger explicit tensor theorem: exponent 70 → 15

GLN's [ApproximateSpans/TensorProduct.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/TensorProduct.lean), theorem near_kronecker, supplies exponent C=70. We derive C=15 under exactly its stated size/height and characteristic-zero assumptions, using a fresh mathematical derivation of its Fourier approximation lemma Hull.near and replacing the downstream conversions. This is an independently derived written mathematical strengthening, not a new Lean proof. The fallback C=47 uses the existing Hull.mem_nearSpan unchanged.

Write H_h(F,T) when every integer functional annihilating F and bounded by h in coordinate sup-norm also annihilates T. Let m≥2, each index set cardinal and dictionary cardinal ≤m, each dictionary entry bounded by m. Assume H_(m^15)(F,T) and H_(m^15)(G,U) and that dictionary D contains F⊗G. Claim H_m(D,T⊗U).

### (i) Connected rounding lemma (constant 2, replacing 3)

Suppose every real multiple of a rational vector t is within sup-distance eta of S+Z^d. In the primitive quotient, the line segment from 0 to L Bt is covered by translates y+eta P for lattice y. Only finitely many such cells meet this compact segment because P is compact. Their closed preimages in the segment form a finite cover of a connected interval; the intersection graph is connected after discarding empty preimages (otherwise the interval is a disjoint union of two nonempty closed sets). Take the cell centered at zero and any cell containing L Bt. Along a chain of intersections, successive centers differ by lattice points in 2 eta P. Therefore that final center lies in W=span_R(Z^r∩2 eta P). The distance from L Bt to W is bounded independently of L by eta times a fixed radius of P. Divide by L and let L→∞; Bt∈W since W is a finite-dimensional linear subspace. Because t is rational and the generators integral, rank over Q equals rank over R, hence Bt belongs to the rational span. Section 3 gives t∈V_(2 eta)(F). The argument includes r=0, where membership is immediate.

### (ii) Use GLN's Fourier lemma at the actual dimensional scale

The source [BohrTransference.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/BohrTransference.lean) proves Hull.near: for real x with H_n and eta≥0, if (2n+1)^d < exp(4 eta^2 n), there is an integer z with x−z near F at radius eta. Here is an independent proof of that input in the needed finite-dimensional setting. Since S is rational, its image S/(S∩Z^d) in the standard torus is a compact closed subgroup. Integrate the nonnegative trigonometric polynomial

    K_n(s−x)=∏_{i=1}^d |1+exp(2πi(s_i−x_i))|^(2n)

against its normalized Haar probability. In each coordinate the Fourier support is the integer interval [−n,n] and every coefficient is nonnegative. The Haar integral kills every frequency not annihilating S: translation by an element on which its character is nontrivial multiplies that integral by a scalar unequal to one. For every surviving frequency, H_n says its pairing with x is zero, so the phase is one. The constant coefficient alone gives a lower bound binom(2n,n)^d ≥ (4^n/(2n+1))^d, using the maximal central coefficient of the binomial sum. If no s∈S were within sup-distance eta modulo Z^d of x, for every s some coordinate has distance r>eta to its nearest integer (0≤r≤1/2). Concavity gives sin(πr)≥2r and hence

    |1+exp(2πir)|² = 4 cos²(πr) ≤ 4(1−4r²) ≤ 4 exp(−4r²).

The other factors are at most 4^n. The integral is then at most 4^(nd) exp(−4 eta² n), contradicting the strict parameter condition. Thus the required s and integer z exist. The torus argument therefore checks the GLN lemma as a written proof independently, without asserting its kernel replay.

Multiplication by any real scalar preserves H_n for rational-coordinate input. Define

    M=m^5+1, eta=1/(2M), e=1/M, n=floor(m^15).

Then n≤m^15 and n≥(99/100)m^15 for m≥2. Since M≤(33/32)m^5, we get

    4 eta² n = n/M² ≥ (256/275)m^5 > (9/10)m^5.
    d log(2n+1) ≤ m(log 3 + 15 log m).

For m≥2, log 3<11/10, log m≤ log 2+(m−2)/2<7/10+(m−2)/2, and convexity gives m^4≥16+32(m−2). Therefore

    (9/10)m^4 ≥ 14.4+28.8(m−2) > 11.6+7.5(m−2) > log 3+15 log m.

The logarithmic condition is strict. The two elementary log bounds follow from finite exponential Taylor sums. Thus apply Hull.near to every scalar multiple of each rational coordinate of T in a Q-basis of K; the connected rounding lemma gives each coordinate in V_e, hence T in the K-nearSpan. Likewise U. This is the same rational basis reduction as Hull.mem_nearSpan but substantially stronger quantitative parameters.

### (iii) Centered witnesses replace extraneous tensor error

For any integral z at distance ≤e from span F choose u=Σ c_f f with ||z−u||∞≤e. Subtract Σ round(c_f) f from both. The integer residue z0 has approximant u0 with ||u0||∞≤ |F|m/2 ≤m²/2 and ||z0−u0||∞≤e. The residues together with the original dictionary F span the full nearSpan; originals themselves have approximant equal to themselves, ||f||∞≤m≤m²/2. The same holds for G. For any pair of these generating integer vectors z,w with approximants u,v,

    ||z⊗w−u⊗v||∞ ≤ ||u||∞ e + ||v||∞ e + e² ≤ m²e+e².

The projected approximant u⊗v lies in span_R D. Therefore T⊗U lies in nearSpan_K(D, m²e+e²). An integer functional λ of height m annihilating D pairs with each such integral tensor generating vector by an integer whose absolute value is ≤ m³(m²e+e²) (at most m² coordinates). This is strictly below 1 because

    m³(m²/M+1/M²) = 1−1/M + m³/M² <1.

All such pairings vanish, proving H_m. This is exactly the stated tensor theorem with exponent 15 instead of 70.

Fallback exponent 47: dispense with connected rounding and refined Fourier parameter; apply the existing Hull.mem_nearSpan with parameter M=m^5+1. Its threshold (3M)^7 ≤ m^47 for m≥2, since (3M)/m^5 ≤99/32 and 99^7<2^47. Then (iii) proves H_m. Both routes keep the original input conditions. The stronger exponent does not by itself solve the nonlocal Seed.Claim or validate the later arithmetic endpoints.

## 5. Consequence for our flagship: compact symmetry recovery, not continuity by fiat

GLN's proof of faithful quotient supplies a constructive pattern for our recorded-history framework. For a topological group G, continuous observations O_i:G→metric spaces, and an authorized target equivalence H of globally invisible translations, define profiles d_(i,z)(g)=dist(O_i(zg),O_i(z)). Assume H is precisely the common zero locus and take any compact set K disjoint from H. The sets d_(i,z)>0 cover K, so finitely many profiles suffice; the maximum of this finite family has positive minimum on K. This is a finite separating report set with a uniform positive corruption/noise margin on K. If one pools by sum/mean of nonnegative distances, cancellation cannot hide a witness. This cleanly connects continuous local separation with our discrete cover-and-certification cost. It does not imply continuity from a positive form: on the real line the rank-one projectors onto e1 for x<0 and e2 for x≥0 have positive semidefinite trace-one values but jump in rank-distance. One needs uniform neighborhood control, exactly the additional ingredient GLN proves in its IsTheta construction. A finite proof for each requested compact exterior does not itself yield one unbounded global finite menu.

For the flagship's three operations, record respectively (1) an exact quotient/fiber and its obstruction, (2) allowed realizations and their costs, (3) complete finite certificates, then (4) explicit compactness/limit and continuity hypotheses to carry those operations into the analytic setting. GLN provides a candidate compelling route from a specific asymptotic finite obstruction to a rich arithmetic model. NIGHTFALL generalizes its finite determination interface and the quantitative tensor step; GLN's source is not evidence that the arithmetic model automatically coincides with our physical clock model. To close a physical or arithmetic unified theory, one still has to construct the relevant fully faithful realization functor, prove the required compatibility/limit estimates, and check that all claimed endpoints match their original statements. The exact higher-dimensional sharp-time positivity obstruction in Conditional Realism must not be bypassed or contradicted.

No outward contact, release, upstream PR, or global priority assertion. The only accompanying checks are exact finite algebra/linear programming controls and rational parameter inequalities, not a kernel certificate.

## Evidence receipt

[Source ledger](../external-methods/gln-20261229/source_ledger.json): 42 pinned source files, 234,218 bytes, every computed Git blob ID and size matched the official pinned directory entry. [Exact Python controls](../external-methods/gln-20261229/check_gln_bridge.py), [output](../external-methods/gln-20261229/check_gln_bridge.log): 47,001 categorized exact checks (16,842 independent primal/dual planar-zonotope comparisons; 600 filtration monotonicity controls; 2,000 centered tensor examples with 18,000 coordinates; 9,559 rational parameter instances). These check the algebraic and quantitative ingredients, not the all-dimensional connected-rounding proof, GLN's full Fourier lemma or any later arithmetic theorem. The paper-level derivations above give the general proofs, including an independent Haar/Fourier proof of the original approximation lemma; none of those written proofs is represented as a new Lean kernel receipt.


## 29 December follow-through: asymmetric tensor law and paranoid replay

[Quantitative tensor determination consolidation](../external-methods/gln-20261229/GLN_QUANTITATIVE_TENSOR_CONSOLIDATION.md) strengthens the source theorem’s exponent 70 via our previous exponent 15 to an asymmetric pair of exponents **4 and 10** (symmetric exponent 10). The reduction approximates only one tensor factor and uses integrality to turn its contraction into a bounded exact annihilator of the other. [Independent finite controls](../external-methods/gln-20261229/check_gln_asymmetric.py) and [log](../external-methods/gln-20261229/check_gln_asymmetric.log): 1,000 exact central-coefficient checks, 2,301 rational parameter controls, 1,000 genuine off-span lattice/tensor instances (945 nonzero contracted functionals). Written general proof, not Lean certification.

[MIT's report](https://math.mit.edu/~drew/gln/) at 15:31 UTC now records the independent Lean paranoid kernel acceptance (exit 0 at 15:27:26, 20:04:58 elapsed); [terminal log](../external-methods/gln-20261229/mit-lean-paranoid-1650.log) SHA256 `67aff61193f977b4026a3da76290b983336e98c1cf346f3215651daa669ad9fb`. Five of eight checks passed, comparator running, two con-ron capacity-limited no verdict; no rejection. This receipt applies to GLN’s proof export, not the new NIGHTFALL theorem.


## 29 December 18:46 UTC — NIGHTFALL theorem independently kernel-replayed

[Seven-module end-to-end certification](../external-methods/gln-20261229/Lean/CERTIFICATION.md) now proves the exact GLN matrix near-Kronecker statement with asymmetric heights 4 and 10 and symmetric witness C=10 rather than the source proof's C=70. All seven independent module kernel replays exit 0, only standard axioms; arbitrary characteristic-zero field proof does not require the first dictionary cardinality bound. This is verification of the strengthened tensor theorem, separate from MIT's replay of GLN and the written physical/realization comparisons.
