# Paper IV — publication-format edition (v2.2 mathematical content)

**Exact Adaptive Phase Retrieval over Finite Fields: Rank–Phase Decomposition and Optimal Query Packing**

The v1.2 analytic rank–phase theorem, original GF(9) witness, GF(5) and GF(16) packets, finite-dimension tables, and coding-bound certificates are retained. Sections 7–8 add complete proofs for the fixed-packing distinction, full-group endpoint, subfield transition, signed digits, exact translation criterion, diamond family, all-degree shield, and odd-cycle obstruction. The manuscript itself contains the generator formulas for every new capacity witness. The cubic fixed-packing obstruction has an additional exhaustive certificate.

## Reproduce

Run with Python 3.10+ (no third-party packages needed for verification):

```
sha256sum -c SHA256SUMS
python -I audit_witness.py
python -I verify_pack.py
python -I verify_bounds.py
python -I verify_f16.py
python -I verify_mrrw.py
python -I verify_fixed_f16.py
python -I verify_capacity.py
```

The included `*.log` files are the outputs from the v2.2 replay. The optional generator `search_pack.py` requires NumPy; run it in a separate directory to avoid replacing the immutable JSON. The two included GF(9) checkers use separate implementations and neither imports the generator. The JSON SHA-256 remains `47ee524dce8d99bc176388a1ec5db72040be40c81d003828ac2c50faf0bdd9be`.

Build the manuscript with `latexmk -pdf manuscript.tex`.

## Source provenance and scope

The v2.0 development consulted the following original research files at preserved repository commits, not merely PR titles:

- #246 `8700db8eb82d45541a49a9fd8000675bef8da850`: `research/nightfall/projects/adaptive-finite-field-decoder-2026-10-29/INDEPENDENT_AUDIT_R1_20261029.md`.
- #267 `d6cf8fb69ad4c23ad8a897f24487dec753372a5a`: `research/nightfall/projects/finite-field/tessera-signed-digit-20261030/THEOREM.md`.
- #272 `ea849dfb30619087bc62b76953024eb3ac687894`: `research/nightfall/projects/finite-field/gf169-sumset-hole-20261030/THEOREM.md`.
- #278 `25b1020ff289546b55f856a509e6b64e97962280`: `research/nightfall/projects/finite-field/tessera-hole-shield-20261030/THEOREM.md`.
- #279 `5e5851ec1584dc1728d6318bd56a6c603`: `research/nightfall/agent-reports/axiom_tile_threshold_20261030/DIAMOND_THEOREM.md`.
- #284 `b98b87119307afd50be45f1f6bb9b9529232e489`: `research/nightfall/agent-reports/axiom_tile_threshold_20261030/P23_GLOBAL_OBSTRUCTION.md`.
- #245 `c013d2a3dd49ebe75835f2e081f80f8b62a4887e`: `research/nightfall/formalization/subfield_escape/RESEARCH_NOTE.md`.
- #255 (Tessera), #252 (Ryev), #243 and Paper C: prior cubic packets and fixed-row obstruction. This version recomputes the 4,369-row, 439-mask obstruction from field arithmetic without relying on the archived collision table.

The full-group equality is presented as a derived consequence of rank–phase decomposition and classical Alon–Füredi grid covering, with its proof included. Héger–Patkós–Takáts' revised January 30, 2014 preprint, Theorems 1.1 and 1.3 and Section 3, was checked directly at https://users.renyi.hu/~patkos/qsearchrevisedpublic.pdf: the upper bound is known even with hyperplane queries; their general lower bound is for the broader subspace model. No first-discovery claim for the hyperplane endpoint is made. The final journal numbering of BSS was not separately verified; the manuscript retains the explicitly versioned preprint theorem citation. Paper III's DOI is author-confirmed.

## Remaining gates

The symbolic proofs introduced in v2.0 and their finite tests are review-draft evidence, not external human referee reports or newly compiled Lean theorems. PR #690 certifies the earlier GF(9) construction, not the general rank–phase theorem. Comprehensive same-oracle historical priority review remains open. No GitHub merge, public deposit, or release is authorized or performed by this package. All-degree diamond transfer is a synthesis of the two archived constructions; its finite odd-degree witness is new to this version. No unresolved packing case is promoted, and the two-query quantum-simulation campaign is separate.

## v2.1 review reconciliation

The author relayed a further AI review of v2.0 reporting no mathematical errors and reproduction of the table entries. The original immutable JSON and verifier code are unchanged. This revision clarifies the five GF(16) dimensions improved over plain counting, identifies the single projective-plane result in HPT, credits Nagura (1952) for existence of a qualifying prime for every packet-size index, and notes the alternative signed-digit witnesses at p=23 and 127. The PDF inside this archive and the standalone v2.1 PDF are byte-identical. The prior v2.0 archive passed its own manifest; its PDF and the separately distributed v2.0 PDF had different byte hashes but identical extracted text. No new Lean or human review claim is made.

## v2.2 review reconciliation

Removed the affiliation byline from the manuscript, explicitly cited Borello–Schmid–Scotti at the intersecting-code distance bound, and identified squares as the running example in the introduction. The latest reviewer checked the GF(9) root partition but did not replay the full JSON tree. Earlier separate review reports of a third replay and an alternative tree have no supplied code or witness and are not counted as release evidence or attributed to the latest reviewer. The two packaged verifiers and the unchanged original witness remain the reproducible certificate. No mathematical statement, coefficient, table, witness or verification script was changed. No external human review or new Lean certification is claimed.

## Publication formatting

Reformatted to match the author’s Wyner and quadratic-influence preprints (AMS article layout, running headers, abstract and bibliographic front matter). The title page identifies Devin J. Wright as Independent researcher, with no manuscript version or program byline. The existing AI disclosure was moved to the front and a table of contents added. Mathematical content, references, witness and verification scripts are unchanged. The included logs are the prior v2.2 replays, not new runs.

## Front-page layout correction

The first-page forced break now follows the existing AI disclosure, not the abstract. The title is balanced over four lines and the main identity is displayed; internal navigation links are black to match the companion preprints. The body from Section 1 onward is byte-identical in the LaTeX source. The original witness, scripts and prior replay logs are unchanged. No new mathematical verification is claimed. The standalone PDF and the PDF in this archive are byte-identical.
