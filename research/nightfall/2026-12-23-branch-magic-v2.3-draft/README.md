# Branch to Find, Magic to Hide: v2.3 (2026-12-23)

**Published:** Zenodo, 23 December 2026, [10.5281/zenodo.25578564](https://doi.org/10.5281/zenodo.25578564), as a new version of v2.2. The published PDF is byte-identical to `Branch_to_Find_Magic_to_Hide_v2.3.pdf` here (MD5 `196e3cb254d8d70c166b756341b75a78`). The record holds the PDF only; `make_bundle.py` in `../2026-12-10-branch-magic-v2/` builds the certificate bundle. The folder keeps its `-draft` name so that existing links work.

By Devin J. Wright; revision prepared with Claude. No outside human review. v2.2 and its files are not changed.

## Status of v2.2

v2.2 was published on Zenodo, 11 December 2026, [10.5281/zenodo.25079019](https://doi.org/10.5281/zenodo.25079019). The published PDF is byte-identical to the PDF in PR 1373 (MD5 `d062e69f877375994427a2090604ad0f`), and the PR's TeX source rebuilds to the same extracted text. The record holds the PDF only, not the certificate bundle.

## Review of v2.2

- **Placeholders:** one. Appendix A says the bundle's archived copy "will carry the DOI (to be assigned)". It is in the published PDF.
- **References:** 96 labels and 51 bibliography entries; nothing undefined, duplicated or uncited. Titles and authors of the five arXiv references, and the titles and dates of the three Zenodo self-citations, match their records.
- **Evidence:** `verify_all.py --sweep` rerun on 23 December: 9 of 9 checks pass. Analytic proofs were not re-refereed.
- **[3,2,2]:** the table's order 3 is right (order-2 marginals of the uniform memory also fit another state). The paper states no 2^L law, so nothing needs L >= 2. Its [3,2,2] tensor-square row, 4, agrees with 2^L at L = 2.
- **Distance saturation (PR 1384):** no conflict. The formula max(h_D, d) matches every saturated row tested (repetition, [3,2,2], simplex, tensor square), and every tested row respects the lower bound. The result is not added here.

## Changes (`v2.2-to-v2.3.patch`)

| Place | v2.2 | v2.3 draft |
|---|---|---|
| Theorem E | every smooth reader's error is "exactly 1" | at least 1, and the least is 1; m >= 2 |
| Theorem B | small-noise sharpness without its hypothesis | "on sets containing a nondegenerate segment" |
| Theorems B, 5.1 | "k+1 is attained" | "the upper bound k+1 is achieved" |
| Theorem 16.2 | pinched state "costs" | states the recovery task, not unique determination |
| Remark 18.3 | normalized projection always used | only for M*eps < 1 |
| Proposition 19.1 | two bounds; lower bound h_B "not settled" | equality h_D(C^[1]) = max(h_B, d_eff h_D(C)), proved |
| Sections 1.4, 1.5 | "New are ...", "what is new" | heading "Inputs and contributions"; "From these the paper proves ..."; "the contribution here is". No claim of being new |
| Example 9.6 | repetition code | length n >= 2 |
| Table 2 caption | lists RM(1,4), RM(1,5) as fully rechecked | lists what the scripts check |
| Appendix A | bundle DOI placeholder | how to build the bundle; no DOI |
| Appendix A | scripts "share no code with the searches" | removed: the repository does not show it |
| Acknowledgments | "directed by" the author; ChatGPT credited for Section 14 | short statement of the author's role (conceived, directed, coordinated, reviewed) and of AI assistance |

The Theorem B and E, Theorem 16.2, Remark 18.3 and Example 9.6 points, and the h_B argument, come from the v2.3 source on `cert/branch-magic-20261210` (82abc04f). That source was not used whole: it lacks v2.2's repairs to Theorems 6.5 and 10.5(d) and open problem 1.

Proposition 19.1 is checked by its written proof and by `check_prop_19_1.py` (600 random cases, 316 with h_B the larger term, no violation). It is not in Lean.
