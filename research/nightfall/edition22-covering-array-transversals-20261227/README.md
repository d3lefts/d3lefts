# Covering-array transversal law for the Edition 22 certificate problem

2026-12-27. Independent research supplement (not a new manuscript edition, journal review or global-priority clearance).

Source: [Edition 22, square.tex, p. 20, Theorem 14](https://github.com/d3lefts/d3lefts/blob/20eed64faa6aeaf28b178f2ebd92b8d801b4796b/research/nightfall/flagship-editions-20-22-20261227/edition22/manuscript/square.tex). Retain its hypotheses, price convention, distinct-label capacity and reduction of physical state pairs to minimal rows (Proposition 6).

## Exact tier-box transversal and price lower bound

Write a rectangle tuple as `(x,y) in F_3^k × F_3^k`. A tier-j box fixes both indices in j coordinates and exactly one index, either x or y, elsewhere. Let CAN(j,k,3) designate the smallest number of words in a ternary strength-j covering array, with CAN(0,k,3)=1.

**The minimum cardinality of a set meeting every tier-j box is exactly 3^k CAN(j,k,3).** In particular, for Edition 22's minimum price certificate,

    h_price(k,q) >= 3^k CAN(j,k,3) >= 3^(k+j),

where j is the marginal purchased tier of q.

Proof, necessity: Edition 22's deletion argument shows every price-certificate witness set W meets every tier-j box. Fix the full row vector x. For each j-subset J of coordinates and each assignment y_J, there is a tier-j box fixing x and y_J. Therefore the columns y in W's x-slice must form a strength-j covering array. There are 3^k pairwise disjoint slices, proving the lower bound, even away from equality.

Proof, sufficiency for the **transversal** only: take a minimum covering array A and W={(x,x+a): x in F_3^k, a in A}. Any tier-j box prescribes a_j=y_j-x_j at the j double-fixed coordinates. A contains a matching word. With that word fixed, each remaining singly fixed coordinate determines x uniquely; hence the box meets W. This proves equality for the hitting problem. It does not by itself certify the required price: earlier-tier overlap and distinct-label capacity matter. Theorem 14's index-one array proof controls those extra hits; general covering arrays need not do so. Do not identify the two optima outside the index-one regime without an additional argument.

## Sharp regimes of the original 3^(k+j) price bound

Theorem 14 characterizes equality by an index-one ternary OA. Consequently the original bound is sharp precisely for j=0,1,k-1,k, or (k,j)=(4,2), with overlapping endpoints interpreted once.

For 2<=j<=k-2, shorten by fixing j-2 columns. This leaves nine rows of strength two on k-j+2 columns. Each column gives two centered contrasts; strength two makes contrasts from distinct columns orthogonal, so 2(k-j+2)<=8, yielding k-j=2. Original words have mutual Hamming distance at least k-j+1=3; disjoint radius-one balls give 3^j(1+2k)<=3^k, hence k<=4. The four-column array (a,b,a+b,a+2b) over F_3 attains the exceptional case. Endpoints follow from one word, three constant words, the sum-zero code, and all words.

Moreover shortening any covering array by fixing j-2 columns gives CAN(j,k,3)>=3^(j-2) CAN(2,k-j+2,3). Thus for j>=2, k-j>=3 the price lower bound is at least (11/9)3^(k+j).

## Five-grid example and independent exact replay

CAN(2,5,3)=11 is classical. Here the price lower bound advances from 2187 to 2673, an exact 22.222...% increase in the **bound**, and 2673 is the exact tier-2 transversal number, not an asserted price optimum.

For a hypothetical ten-row array each symbol in each column occurs at least three times, hence frequencies (4,3,3). Sort the first column into blocks 0000/111/222. Independently permute the symbols of each other column so its middle block is 012. Every other column contains all three symbols in each first-column block; its first block has 36 possibilities and last block six. The resulting 216 candidates form a graph where adjacency means the two columns contain all nine ordered pairs. A five-column array requires a four-clique among the other columns, but exact enumeration yields 1296 edges, 1224 triangles and no four-clique. Padding smaller arrays to ten excludes those too. The cyclic shifts of 01112 and their symbol-negations, together with zero, achieve 11; all ten projections independently checked.

The checker verifies the corresponding 2673-element W against all 174960 tier-2 boxes (213840 incidences, one or two hits per box), and checks all six projections of the exceptional four-column OA. Execute `node check_covering.js`. The included JSON is the independently executed deterministic receipt (JS runtime; no new Lean kernel or quantum hardware run).

## Priority and interpretation

The covering-array problem and value 11 are antecedents, not NIGHTFALL discoveries: N. J. A. Sloane, [Covering arrays and intersecting codes (1993)](https://doi.org/10.1002/jcd.3180010106), discusses the ternary five-column minimum, citing Östergård's upper and Applegate's lower bound. See also [NIST definitions](https://math.nist.gov/coveringarrays/coveringarray.html). The new deduction is the exact reduction from the specified physical-pair tier-box transversal to covering arrays, with its strengthened necessary bound on optimal price certification and explicit sharp/nonsharp regimes. The classical column contrast and code sphere-packing arguments are used as such.

The recursive certification viewpoint also has structural antecedents in [Reiter's diagnosis duality](https://doi.org/10.1016/0004-3702(87)90062-2) and abductive/contrastive explanatory hitting-set duality; fix the objective cutoff as background when comparing against relative unsatisfiable subsets. Theorem 15's common Hamming-ball viewpoint has the close coding antecedent already cited by Edition 22, [Shangguan–Tamo](https://doi.org/10.1137/20M138795X); distinguish the claimed exact conversion and same-clean-profile extremizers from the underlying Helly/common-ball tools.

This supplement is an independently checked research contribution for the active flagship review. It does not replace the current edition, claim global novelty, or alter publication status.
