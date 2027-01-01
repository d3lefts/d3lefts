# NIGHTFALL v18 — Fixed-degree spectral carriers for arithmetic diagrams

Devin J. Wright / NIGHTFALL Research — 1 January 2027

## Main theorem

Fix a finite Galois number field N/Q of degree n >= 2 and a prime ell >= 5 exceeding every prime divisor of n. For **every finite ordered list of subfields of N**, and indeed **every finite ordered diagram of those subfields and arbitrary Q-field embeddings between them**, there exists a Galois number field M/Q, containing N, of exact degree

    [M:Q] = n ell^n,

whose ordinary Dedekind zeta function (equivalently the complete nontrivial zero multiset) determines the entire marked diagram up to a single simultaneous Q-isomorphism of the base N. The decoder takes only the zeta function; no marker locations, list length, arrow count, labels, or tag prime are external inputs.

The degree is independent of both the number of objects and the number of arrows, including repetitions and non-inclusion embeddings. It is not a uniform discriminant bound, nor a uniform finite-zero cutoff, nor a degree-optimality claim. The statement is about arithmetic-local construction and intrinsic decoding, not the claim that encoding arbitrary data into an integer is new.

This extends v17's common-tag degree n ell^(sum_i [K_i:Q]); either construction may be used for a shorter list. For ten marked cubic fields in an S3 normal closure, ell=5 gives degree 93,750 rather than 6*5^30 (an improvement by factor 5^24).

## 1. Marked class-field realization

Write G=Gal(N/Q), so |G|=n. For a finite sequence of desired nonzero vectors in F_ell^G choose distinct rational primes q_0<q_1<...<q_s completely split in N(zeta_ell), different from ell. Such primes exist by Chebotarev. Pick a prime w_j of N over each q_j.

Prescribe local characters of N_v^* into a fixed additive C_ell=F_ell. For q_j each place v over q_j is uniquely of the form g^{-1}w_j (the decomposition group is trivial). Identify each completion with Q_(q_j) by the canonical Q_q-linear isomorphism. Choose a character of Q_(q_j)^* into C_ell vanishing on a uniformizer, nontrivial on residue-field units, and fix that same character at every place over q_j before multiplying by the requested vector coefficient. Such a tame character exists since q_j≡1 mod ell. At all other N-places above rational primes <=q_s prescribe the trivial character.

By the **marked** Grunwald-Wang character theorem (Milne, Class Field Theory, VIII Theorem 2.4; Lorenz–Roquette Theorem 1 and Theorem 2), there is a global idele class character of order ell restricting to these exact local characters; the order is ell because ell is odd and at least one local character has that order. Global class field theory gives a cyclic E/N of degree ell with its fixed C_ell marking. This is stronger than merely prescribing unmarked local extension fields, which would not control relative scalar coefficients.

Take M to be the normal closure of E over Q; it contains N. For each g∈G, let E_g be the conjugate of E by any extension of g, unambiguously defined because E/N is Galois. Restriction gives an injective homomorphism V=Gal(M/N)→∏_g Gal(E_g/N)≅F_ell^G. Transport the original cyclic marking by g. It is independent of the lift, since the Gal(E/N) action by inner conjugation is trivial. In these transported coordinates, conjugation by any lift of h∈G permutes coordinates by left translation. To see this directly, restriction at coordinate hg of the conjugate of v by a lift of h equals the transported restriction at g of v; differing lifts induce the same marking because the restrictions are cyclic. Thus no independent coordinatewise scalar twists occur.

At q_j, using a prime of M above the chosen w_j, restrictions of tame inertia to the E_g are the specified multiples of the same local Artin character. The inertia is therefore the line spanned by the prescribed vector in the product; it is nonzero, tame, cyclic of order ell. At all undesignated rational q≤q_s the entire extension M/N is locally split (each conjugate of E splits there).

Choose the first prescribed vector q_0 to be the coordinate unit at 1∈G. Its conjugates span all n coordinate lines. Hence the restriction injection is onto, V=F_ell^G, and [M:Q]=n ell^n. Since ell is coprime to n, V is its unique Sylow ell-subgroup; it is normal and abelian.

## 2. Intrinsic spectral decoding and synchronization

As in v16–17, the complete nontrivial zero multiset of completed Dedekind xi determines the ordinary zeta by Hadamard factorization, its functional equation, Stirling's formula and normalization on the positive real axis. A Galois field M is determined by its ordinary zeta (Gassmann/Perlis or Chebotarev of completely split primes). Recover ell as the largest prime divisor of [M:Q], V as the unique Sylow ell-subgroup, and N=M^V. The first rational prime whose inertia order in M/Q is divisible by ell is q_0, since N/Q has degree prime to ell and every earlier prime splits in M/N.

The inertia line at any chosen prime over q_0 has a regular orbit of coordinate lines under G; these are an intrinsic G-torsor of axes. Select any reference axis o and any nonzero generator of its line. Transport it by G to all axes. Because the orbit is regular, this calibrates a basis with no ambiguity other than a common nonzero scalar; changing the reference axis only reindexes the same calibrated vectors. Changing a prime above any q translates that local vector by G. Both changes are harmless.

For a nonempty subset S of the torsor with anchor a in S, define its projective marker by coefficient 2 at a, 1 on S\{a}, zero elsewhere. This marker determines S as its nonzero support. It also uniquely determines a: for |S|=1 it is the sole point, while for |S|>=2 the anchor has twice the common coefficient of the rest. If two distinct points both satisfied this property, comparison yields both c=2d and d=2c for nonzero coefficients, impossible since 4≠1 in F_ell (ell>=5). This proof remains valid when |S|=2, where frequency counting alone would fail. A nonzero constant-coefficient line is recognizable in the calibrated basis and cannot be an anchored marker when n>=2.

In construction coordinates, for a subgroup H=Gal(N/K), prescribe the marker of H anchored at 1. Upon choosing any prime over this data prime, the observed support is uH and anchor u in the axis torsor. To a fixed reference o∈G apply the unique left translation o u^{-1}; support becomes oH. Its setwise stabilizer under left translation is oHo^{-1}. Taking the fixed field yields o(K). This holds for every marker, with the same o, independent of the individual prime choices and scalar generators. Thus all objects are recovered in their actual relative arrangement rather than merely up to independent abstract isomorphisms.

Use one such prime for each ordered field. A constant line terminates the object list. The decoder scans rational primes with ell dividing the inertia order, starting after the first calibration prime; there are no unplanned such primes through the final constructed marker. The terminator tells it when to stop the object phase, even if later primes ramify.

## 3. Beyond lists: recover arbitrary field embedding diagrams

Let objects K_1,...,K_r be embedded in the same N. Allow any finite ordered list of Q-field embeddings f:K_i→K_j, including parallel arrows, automorphisms, and those not given by inclusion. Each f extends to some g∈G (normality and separability of N). Its restriction to K_i is the arrow; different extensions of f need not coincide, but any is acceptable for the encoding.

The regular axis torsor also encodes this g: prescribe the anchored marker of {1,g} at 1 when g≠1, or of {1} for the identity. After translation of observed anchor u to reference o, the other axis is og. The unique group element carrying o to og is ogo^{-1}. Its restriction to the reconstructed object o(K_i) is exactly the transported embedding o f o^{-1}. If the marker is singleton, decode identity. This preserves the actual arrows, their compositions, and every equality between composite arrows.

To make the arrow phase self-delimiting without supplying object indices or arrow count, use the same two marker types. After the constant object terminator, encode each arrow by:
- i singleton markers followed by a constant marker;
- j singleton markers followed by a constant marker;
- one anchored group-element marker.

An additional constant marker where the next positive source index would begin terminates all arrows. The decoder knows its parsing state; constants used as internal delimiters are not mistaken for end-of-list. The number of markers is finite and can grow, but the carrier degree remains n ell^n; all are produced by the same one cyclic E/N construction. The choice of a common reference o conjugates both objects and arrows together, specifying one simultaneous base-field isomorphism.

Corollary: arbitrary finite ordered diagrams of finite etale Q-algebras split by N are determined as well, by recording the finite product decomposition into intermediate fields, the component choices, and the corresponding field embeddings; the numerical component indices can use the same unary delimiter grammar. This is an encoding of finite arithmetic diagrams, not a claim that arbitrary correspondences, motives, or infinite diagrams can be recovered without additional work.

## 4. Degree-one lists, and degree tradeoff

For N=Q and a nonempty ordered list of r copies of Q, take r distinct primes q≡1 mod 5. The sum of the marked C5 characters from their degree-five cyclotomic subfields determines a cyclic degree-five field whose only ramified primes are exactly those r primes: at each q the character is nonzero on inertia and all other summands unramified. The zeta recovers this normal field and hence r. Its prime degree distinguishes it from n ell^n for n>=2. If a diagram rather than a list has base Q only, one can embed it in any nontrivial fixed auxiliary Galois N and apply the diagram theorem.

For shorter lists use the v17 compressed construction n ell^(sum object degrees), or the v18 fixed-degree construction, whichever has smaller carrier degree; the latter additionally encodes arbitrary arrows. This is a choice among sufficient constructions, not information-theoretic optimality. With fixed base degree and growing diagram complexity, ramification/primes/discriminant carry the extra information. Hermite finiteness rules out a uniform discriminant cap for unboundedly many distinct diagrams.

## 5. Verification and sources

- Marked Grunwald-Wang: J.S. Milne, Class Field Theory, VIII Theorem 2.4, https://www.jmilne.org/math/CourseNotes/CFT.pdf; Lorenz–Roquette, https://www.mathi.uni-heidelberg.de/~roquette/grunwald.pdf, Theorems 1–2. Both are established inputs. The exact prescribed character, rather than local extension isomorphism alone, is essential.
- Earlier v17: https://github.com/d3lefts/d3lefts/blob/db00a4b7dfb806290f51569fbfadc1c8ac03685b/research/nightfall/openai-math-one-cycle-20270101/SYNCHRONIZED_ARITHMETIC_CONFIGURATIONS_V17.md
- Classical spectral field determination: Drew Sutherland, https://math.mit.edu/~drew/ArithmeticEquivalenceLectureNotes.pdf.
- The finite module and marker decoder, the class-field realization and ordinary zeta decoder are presented as written mathematical proofs. Lean certification below covers selected finite algebraic lemmas, not the entire arithmetic theorem. Exact computational checks are independently supplementary. No world-first or optimality assertion is made.

## 6. An unconditional information-cost lower bound

Fixed degree is not free. Let s be the number of intermediate fields of N (s>=2), m=ell^n(1-1/ell), and w=(ell^n-1)/[N(zeta_ell):N]. For any universal uniquely decodable scheme using carriers with Gal(M/N)=(C_ell)^n, if every ordered length-r field list admits a carrier of absolute discriminant at most X_r, then

    log X_r >= m r log s - O_{N,ell}(log(r+2)).

Indeed G acts on the s^r ordered lists by simultaneous conjugation, so there are at least s^r/n different marked configurations. Each decoded Galois carrier can represent at most one. By Wood, Theorem 3.1 (https://arxiv.org/abs/0811.3774), the number of elementary abelian degree-ell^n extensions of N with relative discriminant norm at most X is O_{N,ell}(X^(1/m)(log X)^(w-1)); the discriminant is fair for prime-exponent groups because every nonidentity tame inertia element has the same discriminant exponent m. Since absolute discriminant equals |D_N|^(ell^n) times the relative discriminant norm, the same upper bound, with adjusted constant, applies to carriers. Comparing counts and taking logarithms yields log X_r >= m r log s - O(log log X_r); if log X_r already exceeds 2m r log s the claimed lower bound is immediate, otherwise log log X_r=O(log(r+2)). This is a worst-case lower bound in the stated class, not a claim that the construction attains it.

For the specific intrinsic marker protocol, each of k prescribed completely split rational marker primes is tame with inertia order ell; its absolute discriminant exponent is n m. Thus |D_M| >= (product of the k distinct marker primes)^(n m) and in particular log |D_M| >= n m log((k+1)!) >= n m(k log k-O(k)). Any other ramified prime only increases the discriminant. This explicitly separates fixed carrier **degree** from unbounded **discriminant** cost. No uniform finite-height zero measurement or polynomial discriminant bound for the realization is asserted.
