# NIGHTFALL Research · What a Record Preserves
## Private synthesis 21.1 · 27 December 2026

The 26-page opening study integrates the work of Devin J. Wright in the NIGHTFALL Research community with Determination Under Evolution. The 779-page reader follows it with the 484 pages of Edition 20, 248 pages in thirteen additional manuscripts, and the two priority studies (11 and 10 pages). Four of the deposited titles already occur inside Edition 20. No manuscript is included twice as a separate study. Earlier running page numbers remain in the source works. Use the reader's physical page numbers, table on page 25 or outline.

The Zenodo listing identifies 16 preprints and one doctoral prospectus. Each entry has a direct public link. The text copies are saved versions matched by title and subject. This is not a claim that each PDF has the same bytes or revision as the deposit. Dates in the concordance refer to the records. No publication or public update accompanies this private synthesis. Each retained work keeps its own credit and license terms.

## Reading and replay

- Start with the short PDF in this package. The two PDF outputs are reproducible from the included source. The large reader is also supplied separately.
- threshold.md gives the unified risk and price argument, the 2/7 transition and the 3q purchase theorem from pages 19–22. proofs.md covers pages 11–18. The editorial ranking on page 3 uses scientific scope, the specificity of the comparison and the potential for reuse. It does not rate a preprint as externally accepted.
- tables/register.csv joins the Zenodo record, local manuscript version and source hash to the physical page interval of the integrated reader. For four included works the hash identifies their containing volume. register.json contains source metadata. provenance.json records the comparison scope.
- Earlier mathematical and physical research is by Devin J. Wright. This synthesis, new proofs, illustrations and checks were developed with assistance from OpenAI. The new arguments await independent review and priority comparison. The scripts use distinct checks in the same project, without implying an outside review.
- review.md records scope, transfers, negative controls, revisions and the next independent test.

The mathematical checks use the Python standard library except for the direct matrix replay in test_transition.py, which uses NumPy. The document rebuild additionally uses the pinned packages in requirements.txt. Run in a fresh extraction from the directory containing this README. Use Python 3.12 with assertions enabled. The build is offline once dependencies are installed.

```bash
sha256sum -c SHA256SUMS
python3 grid.py
python3 verify.py
python3 crosscheck.py
python3 menu.py
python3 check_menu.py
python3 -m pip install -r requirements.txt
python3 transition.py
python3 test_transition.py
python3 build.py
python3 check_reader.py
```

The build writes its two documents under build/. It first creates a temporary raw.pdf in the working directory. The verifier compares extracted text and a 0.6-scale page render of every source page, together with its internal destination page and external URI multiset. It checks the 26 new pages across editions, resolves all bookmarks and checks all 17 links on the concordance. The publication inputs are preserved. The SHA-256 manifest describes the delivered files before regeneration. PDF serializers and libraries can change internal identifiers. Compare content and destinations with check_reader.py.

## Data and checks

- grid.py sorts the equal-cover classes and prunes the dominated Cartesian capacity frontier. tables/tiers.csv, tables/paired_prices.csv and tables/peaks.csv give exact prices, increments and ratios. The free_menu column means any subset of joint labels, with the same unit charge.
- verify.py enumerates all 228,484 pairs of legal labels. It checks the summed capacity lower bound against actual partition covers at all 484 demands. It calculates the largest ratios independently through four grids by enumerating unpruned capacities, and checks product ideals and arbitrary block spaces over the two-element field.
- crosscheck.py compares actual partial traces to classical deletion decoders, checks all 66 nonzero binary codes of length four and all 4,356 ordered products, tests four additional incidence models and encloses the asymptotic constant using rational series bounds. No numerical limit fit enters the proof.
- menu.py emits tables/witness_65.json. The two lists each give regions as integer bit masks in row order, with the low bit at the upper left. Import purchase(k,q) for other demands. Output size can grow exponentially.
- check_menu.py reads that file and recomputes eligibility, rectangle containment, distinctness, purchase restrictions and sorted-capacity lower bounds without importing the generator.
- The logs are the captured runs. The mathematical tables and witnesses were reproduced from the scripts in an empty working directory. No prior Lean development was recompiled during this synthesis. Earlier certification statements retain the scope stated in the source works.

- transition.py generates the exact two-grid purchases in tables/original_65.json and checks the common estimator for every strip pattern through six grids. test_transition.py computes individual outcome counts without relying on the estimator, compares all 576 paired strip shapes (7,225,344 entries), and verifies both purchase lists and lower bounds.

The joint construction now describes one price relation. Take S equal to the rescaled tensor power of the old estimator L, and vary the weight of the original product observable from zero to one. At zero weight the required error is zero. At unit weight it is 4/9. At two grids and demand 65, tables/witness_65.json contains the 603 and 792 purchases at zero weight. tables/original_65.json contains the 195 and 216 purchases at unit weight. The exact transition for attaining the full-menu error with three undamaged labels occurs at 2/7 for all k at least two. The value uses the normalization in threshold.md. A complete price table at every intermediate weight and every damage budget is outside this claim.

The included fonts have their distribution notices under fonts/. No network connection or access token is needed to rebuild from the included manuscript copies.
