# NIGHTFALL • Priority evidence for Edition 22

Research date 27 December 2026. This companion to NIGHTFALL_Priority_Audit_22.pdf contains the report source, comparison ledger, search and retrieval records, exact controls and expected results. The 42-page Edition 22 manuscript is identified in INPUTS.txt. No changes were made to that manuscript.

## Read in order

- Read the report for the verdict, derivations and bibliography. Its TeX source is in paper/. The report can also be read in report.txt.
- Use sources.csv to trace each numbered comparison to a passage. METHOD.md explains the scope, evidence grades and unsuccessful retrievals. discovery.csv is an uncurated index and may contain unrelated material.
- Read graph.csv for the four structural transfers and their assumptions. The short version of the recursion claim is on pages 2–4 and 12 of the report.
- Consult checks/ for exact calculations. The exploratory search for the eleven-word example is separate from checking its validity.

## Replay without external packages

Use Python 3.10 or later, with assertions enabled. The checks were run on CPython 3.12.16. From the top directory run

    python replay.py

This verifies the SHA-256 manifest and executes four scripts, checking output against the archived logs. It reads no private account, remote service or external dataset. An optional exploratory script can be run via python checks/findca.py. The fixed eleven-word design is already embedded and checked in checks/tier.py. Its verification never depends on random search.

To generate the PDF from the included manuscript, use a standard TeX Live installation with pdfLaTeX, Latin Modern, AMS, TikZ, booktabs, tabularx, microtype, fancyhdr, geometry and hyperref.

    sh paper/build.sh

TeX build identifiers and fonts can vary by installation. The report PDF supplied separately was rendered with pdfTeX 1.40.26. Its original digest is recorded in INPUTS.txt. The chat storage service may re-encode a PDF. The archive contains text and source for comparison. Replaying the calculations makes no finding about historical priority.

## Review status

This is a private provisional assessment. The auxiliary results are separate from the manuscript. Nothing in this package establishes a first publication date. The evidence record is provided for adversarial checking and attribution.
