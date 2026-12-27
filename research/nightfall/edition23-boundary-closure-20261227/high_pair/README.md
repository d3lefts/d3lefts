# High-side tier-two price certificates: both endpoints closed

For every ternary strength-two covering array A⊆F_3^5 of at most 17 distinct words there exist ten two-coordinate cells whose intersections with A are nonempty and pairwise disjoint.

**Proof.** Let S⊆A consist of words having a singleton two-coordinate cell in A. S is nonempty because each two-coordinate projection has nine nonempty cells and fewer than 18 rows. If two words of S agree on two positions, choose the ordinary nine-cell partition on these positions. Replace the common cell by a singleton cell for each of the two words. This produces ten disjoint nonempty intersections with A.

Otherwise S is a ternary code of length five, distance at least four. Let s=|S|. The sum over unordered word pairs of their coordinate agreements is at most s(s−1)/2. For each coordinate, the symbol counts n_a with sum s give sum_a binom(n_a,2)≥(s²/3−s)/2 by Cauchy–Schwarz. Thus 5(s²/3−s)≤s(s−1), whence s≤6. Every nonempty code may be translated coordinatewise so it contains zero.

There are exactly 12 normal forms under arbitrary coordinate permutations and independent ternary symbol relabelings, with sizes 1,2,3,4,5,6 having respectively 1,2,5,2,1,1 forms. The exact checker enumerates all codes containing zero by clique expansion in the graph of 243 words joined at Hamming distance ≥4; there are 1,112,2216,5760,960,192 codes by size. It builds the orbit of every proposed normal form by moving any one of its words to zero, permuting coordinates, and independently swapping each coordinate's nonzero symbols. The orbits are disjoint and their union equals the exhaustive sets. This tests completeness independently of the original C++ canonicalization.

For seven of the normal forms, choose 10−s geometrically disjoint cells in all of F_3^5 avoiding S, as listed explicitly in check_high.py. Their intersections with A are nonempty by strength two; adding one singleton cell for each word of S gives ten disjoint nonempty intersections.

For the five remaining forms, use exact rational nonnegative weights w_C supported on cells C missing S. Each such cell contains ≥2 words of R=A\S, because a cell with exactly one word would place it in S. The checker verifies sum_{C∋r}w_C≤1 at every word r outside S. Counting yields |A|≥s+2 sum_C w_C. These five verified bounds are 53/3, 52/3, 124/7, 87/5, 18, all strictly above 17, contradiction. Hence every A≤17 has the claimed 10-packing. QED.

## Price consequence

Under Edition 22's stated physical small-weight minimal-row reduction and distinct unit-price physical reports, let H=1,323,008 and d∈{1,2}. Any price certificate at q=H−d meets every tier-two box and each of its 243 fixed-x slices W_x is a strength-two covering array. If some W_x has ≤17 words, use the proved ten disjoint cell intersections in that slice. Start with the full through-tier-two menu, giving each witness exactly H hits. Remove d distinct label copies of each of these ten cells in that slice; in every other slice remove d copies of a nine-cell partition. Each retained witness loses at most d hits. The menu removes (9·243+1)d reports, strictly more than the optimum price permits (9·243)d. This contradicts its being a price certificate. Copies exist in the stated 14²·4³ parallel classes per shape, and removals confined to distinct slices are distinct labels.

Thus every W_x contains at least 18 words, yielding h_price≥18·243=4374. The existing index-two OA upper bound is 4374 throughout tier two. Therefore

    h_price(5,1323006) = h_price(5,1323007) = 4374.

This independently proves the two formerly unresolved high endpoints, not the four low endpoints. The previously established terminal value h_price(5,1323008)=2673 is unchanged. Combining with prior interior results gives exact 4374 on 319493..1323007. The proof is of this finite price model under the cited row-reduction hypothesis; no global priority, new Lean certification, or independent human review is asserted.

## Reproduction

Run python3 check_high.py in an ordinary Python 3 environment, no external modules required. The checker exhausts the code orbits and verifies the static packing and exact rational counting certificates. The original discovery routine dual.py used numerical LP to locate weights but converts and verifies rational values; it is unnecessary for replay. The static_pack.py discovery script is unnecessary for replay as well. No numerical infeasibility assertion enters the theorem.
