# NIGHTFALL replay and finite-height corollary — Levine's two-player hat game (99a)

**Finding:** All computational portions of Yanis Boudali's proposed 7/20 upper bound were reproduced successfully on a fresh extraction of the published supplement. The independent checks in this package support the finite inequality and enumeration components. This is not a Lean formalization of the full theorem, nor a claim of human peer review. The mathematical proof belongs to Boudali. The repository's asterisk must remain until its maintainer decides otherwise.

Source: https://zenodo.org/records/25138845
- Supplement SHA256 0bb963dfbceacd80426ceea88dde1b8557a818cb109c23017a37c0910fd1a263
- Paper SHA256 a807aa6a10e0250fef7f27bb131b50516bd93cf0083ff18d86fa64d4752f2ddc
- All archive SHA256SUMS and original source manifests passed.
- GCC 14.2.0 and NumPy 2.3.5, two worker threads. Original instructions followed without skipping old triple enumeration; all three commands exited successfully: `AUDIT PASS`, `CONTROLE PASS`, `COMPARISON PASS`.

## Complete replay results
- Original census: 6,462 sections, 6,949,440 distinct extensions, 6,943,336 exact initial exclusions, 1,193,201,632 colorings, 6,104 retained. Coverage/digest exactly matched reference.
- Alternate traversal: all 6,462 sections and all 24,920,741 leaf paths covered.
- Both old and new author triple programs independently replayed all fourteen stated maxima.
- 1,062 recursive configurations, 3,166 linear exclusions, 109 one-coset exclusions, 38 remaining. Joint coverage 1,081,049 raw partial identifications into 18,975 tested cases; 1,766 first-test survivors, 1,465 terminal survivors; 222 fixed and 144 free final certificates, zero uncovered.
- Controls passed, including four perturbed tight certificates rejected; independent literal tests verified as documented in the attached checkpoint.

## Independent implementations
See README.md and all independent_* source/logs. They check 27,329 canonical 3D orbits accounting for 65,766,991 patterns; all 929 weighted and 19,938 unweighted excluded sections; the 3,166 supplied 15-pair linear and 109 regrouping inequalities; 38 caps; 1,062 recursive tables; the exact 147 representatives; all 366 terminal numerical certificates; all 185,281 quartets; the 1,081,049 raw joint configurations and exact set of 18,975 tested keys.

## All finite heights: conditional exact values

Let W_h be the maximum number of wins among the 4^h equiprobable ordered pairs of h-bit stacks. Here is a short independently reconstructed construction that attains floor(7*4^h/20) for **every** integer h>=1, rather than only the first thirteen. This sequence and recursive attainability were already reported in Stan Wagon's 2014 discussion (https://stanwagon.com/potw/current_solutions/s1179.html); we do not claim novelty for the sequence or its attainability. See also Bouquet et al., https://arxiv.org/pdf/2508.01737, Lemma 25 and Theorem 26 for a related combining construction. The all-height corollary is conditional on the proposed global bound being mathematically accepted.

Call a pair of deterministic strategies standardized if each maps all-zero and all-one observed stacks to the same position. Given standardized S on h hats and T on m hats, construct a strategy on h+m-1 hats: inspect the h old hats; on a nonmonochromatic prefix apply S, otherwise apply T to one common old coordinate (bit zero) and the m-1 new hats. Each selector returns the mapped physical coordinate. The construction is standardized. If both prefixes are nonmonochromatic, the payoff is unchanged. With exactly one monochromatic prefix, the old monochromatic color is independent of the other prefix and the selected coordinate of the other player's stack has fair marginal even when it is the overlap coordinate, because the nonmonochromatic prefix is invariant in law under bit-complementation. Hence the conditional win probability is 1/4 for both the original standardized strategy and the new one. With both prefixes monochromatic the overlapping coordinates and new hats are independent fair, and T has win probability w(T); the original strategy wins 1/4. Thus w(S*T)=w(S)+(4w(T)-1)/4^h, since both prefixes are monochromatic with probability 4/4^h.

In raw wins, this yields W_new=4^(m-1)W_old+W_T-4^(m-1) (since the old one black-black assignment contributes). Two explicitly standardized base pairs achieve W_2=5 and W_3=22 (see finite_all_h.cpp). Begin with the one-hat strategy W_1=1. Repeatedly compose with the three-hat base for odd heights (W_{h+2}=16W_h+6), and compose each odd-height result with the two-hat base for even heights (W_{h+1}=4W_h+1). Direct induction gives W_constructed(h)=floor(7*4^h/20). A separate literal C++ scorer checked every ordered stack pair for h=1..13, matching the recurrence; the proof itself is exact for arbitrary h.

If the upper bound C99<=7/20 holds, integer wins imply W_h<=floor(7*4^h/20), so equality holds for every finite h>=1. This answers all finite heights at once, with no additional upper-bound computation.

The two-player optimal value in the infinite measurable formulation and the supremum over finite heights coincide by Boudali's Lemma 2.2. No global novelty or priority claim is made.
