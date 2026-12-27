# Edition 19.2 · 26 December 2026

## Design before the fresh checks

Goal. Given a family of reports and a scalar target, determine the cheapest fixed selection retaining the best worst-case error. The baseline is Edition 19.1, Study 00, Corollary 3 and Theorem 6. The starting archive has SHA-256 991223fd1620b3cad56c53e509a524bd5c802a2c4fcaf6a52dc05b7d86b99024. All 160 entries matched the source edition before revision.

Primary hypothesis. In a finite menu with an attained exact affine dual for every subfamily, retaining the optimum is equivalent to retaining the support of at least one full-family optimal certificate. A stronger goal is to derive the dual directly for finite-dimensional compact convex input models with affine scalar targets and per-report symmetric norm errors. Include zero radii, exact and duplicated reports, a constant target, no reports, and compatible midpoint reports. Test whether dual support persists for monotone prices and a prescribed loss of accuracy. Look for failure under nonconvexity. A statement about minimum support should not follow from the support of one arbitrary optimizer.

The initial source for comparison is Study 02, Sections 1 and 7, and Study 00, pages 3 and 4. Check primary literature on linear optimal recovery and support constraints before describing the contribution. The threshold for significance is an exact link from the estimation problem to a verifiable minimum-cost design, with an application that changes the preferred design as the noise changes. No first-use or record claim is planned.

Audit. Compare independent rational primal and dual computations on small models, including degenerate and perturbed inputs. For the nine-site case count literal regions and optimal triples without collapsing identical report types. Verify the price change on differently priced reports using enumeration independent of the proposed structural optimization. Check an incomplete design with a counterexample. Retain the original sign, layout and scalar checks. Verify source and reader links, the offline exhibit and a clean build. The intended stopping point is proof, finite reproducibility, and a tested integrated release, with the written proof pending outside review.

Editorial task after the theorem. Map the mathematical and physical results to the three questions used by the flagship. Distinguish that organization from any universal bound on the number of reports.

## Outcome and decisions

Theorem 8 identifies the least acquisition cost at a given error in three ways. Choose a fixed menu, choose the support of a qualifying affine score, or meet all pair-separation requirements. The proof treats the exact coordinates first and then extends a linear functional on a graph in a maximum norm. It avoids an interior-point assumption at a zero radius. Only the score direction needs convexity. The nonconvex control with target x squared at −1, 0 and 1 has zero nonlinear error and best affine error 1/2. A duplicate-report control prevents interpreting a single optimizing support as necessary. Corollary 9 deletes linear dependencies. Its dimension bound can be attained.

The application reuses Study 08's code and Study 00's full-menu loss as the input to the next optimization. The design space is the set of distinct eligible regions, including the uninformative empty region. There are 328 that see no rectangle, 126 that see one and 24 that see a strip. The three selected row-pair strips carry the score with intercept −1/9 and weights 2/9 on the probabilities of all-positive rectangle signs. Theorem 6's perturbed lotteries turn three diagonal requirements into a lower bound with disjoint sets of separating reports. Two orientations and four realizations of each line give 128 triples at unit prices below saturation. A single optimum does not identify which reports can be eliminated simultaneously. The true cost here is a count of matrices on the stated observation interface. It makes no assumption about the number of copies needed to obtain one.

## Cost calculator in panel 05

Give every single-rectangle region price 1 and every strip region price p > 0. Use q = 1 + s + 2t, where s is the number of announced losses allowed and t the number of hidden replacements allowed. Keep the risk of the clean full menu fixed. At saturation buy nothing. Below saturation with strictly positive noise, only strips contribute. Buy q parallel families at cost 3qp through q = 8. Larger q is infeasible.

For exact data use k complete parallel families and q − k single-rectangle copies per rectangle. The minimum price is

    min  3kp + 9(q − k)     over integers max(0, q − 14) ≤ k ≤ min(q, 8).

An empty range is infeasible. To verify the lower bound let M count strips and J count single-rectangle regions. Then 3M + J ≥ 9q, M ≤ 24 and J ≤ 126. For the relaxed linear program minimizing pM + J, if M exceeds 3q it can be reduced. Otherwise take J = 9q − 3M. The remaining endpoints for M are 3 max(0,q − 14) and 3 min(q,8). Both are attained by the indicated families, so a fractional solution cannot improve the displayed answer. At a price tie use the design with the smaller number of reports. For arbitrary positive prices without failures, Proposition 10 gives the separate directed cut formula.

## Physics and organization

In the projected first-jet model the design is fixed in advance and the momentum line is known at decoding. Each line and coordinate can have its own exact score on the chosen reports. Restrict the linear signals to a full-dimensional compact ball, then extend exact recovery by scaling. Theorem 11 gives the deletion criterion. Study 10, Theorems 6.1 and 6.2, supply the ranks, lower bound and surviving triples, yielding 3 + s + 2t pairs. The square uses 3(1 + s + 2t) while strip copies last. The common criterion explains why a common clean count need not imply a common cost of failures. No assertion about all gravitational signals realizing the entire linear test space is needed.

The guide and Three_questions.tsv map 36 indexed results across all eleven studies to observation, optimization and certification. The separate report roles required, optional and unused refer to membership in the inclusion-minimal cheapest qualifying menus. These are two different classifications. The ten earlier studies and the historical lineage retain their original files.

## Evidence and limits

* Checks/selection.py compares clipping the difference body with explicit dual candidates on 60 rational examples. There were 615 fixed menus and 867 price and accuracy cases, including infeasibility. See Selection.log.
* Checks/prices.py counts physical regions and triples, compares all 32,768 retained pattern selections with the cut and parallel-family calculations for 16 price schedules, and checks 12,906 local sign histograms for nine perturbed witnesses at three tolerances. See Prices.log.
* Checks/reliability.py enumerates short received words and tests q through 24. In the first draft of the rank check the pivot was read from a stale row. It was corrected to use the current row entry after elimination. Separate determinant calculations checked all 1,750 triple ranks over 50 lines and the 21 pair-loss controls. These finite cases supplement the symbolic proof. See Reliability.log.
* The exhibit arithmetic passed 9,936 price and failure settings against capacity bounds, in addition to the sign, layout and state-class checks. Local browser tests used three widths. See Exhibit.log and Exhibit_browser.log.
* The 13 earlier NineSites lemmas and the five ReportSelection lemmas were compiled with Lean 4.36.0 and the pinned Mathlib. See NineSites_Lean.log and Selection_Lean.log. The new lemmas are works_iff, cost_iff, full_accuracy, pair_test and disjoint_floor. The formalization assumes its fixed-menu analytic inputs. It does not verify the Hahn–Banach proof or the physical realization. The earlier broad audit receipts remain historical.
* A clean rebuild matched all three top-level PDFs byte for byte. The 430-page reader has 470 bookmarks and 2,837 internal links. Rebuild.log records the page and navigation checks. SHA256SUMS covers the delivered source, outputs, checkers and logs except for the manifest itself. Commands and tool versions appear in README.md.

## Literature comparison and next audit

Study 00, page 20, lists the exact references. In particular, compare Geng, Xie and Modarresi, arXiv 1910.07672, Theorem 5, on sparse dual support for essential scenario constraints. The present design problem allows nonunique scores, duplicate reports and prescribed rather than necessarily optimal error. Pair separation draws on test cover and the reliability law uses standard error and erasure accounting. Ettehad and Foucart provide the optimal recovery comparison. These are related mechanisms. The specific application and general equivalence are presented for review without a priority claim.

The checks use different mathematical calculations within one production process. They are not an external referee assessment. A useful independent review would try to break the affine certificate with a singular joint image and mixed exact and noisy reports, then reconstruct the nine separating sets directly from the sign laws without the layout checker. The exact threshold inequalities are essential.
