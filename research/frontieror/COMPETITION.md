# Competition protocol — 2026-12-22

Sources checked: [official site](https://frontieror-challenge.com/), [white paper v3 (21 Dec 2026)](https://frontieror-challenge.com/white-paper.pdf), [FAQ](https://frontieror-challenge.com/faq), [submission format](https://frontieror-challenge.com/docs/main/submission-format), [starter integration](https://frontieror-challenge.com/docs/main/example-code), [getting started](https://frontieror-challenge.com/getting-started). Recheck before each submission; Stage 2 details are pending.

## Operating constraints

- Testing terminates 27 Dec 2026 at 23:59 EST; four attempts per team per day; algorithms and revisions must be agent-generated.
- Stage 1: Jan 4–29, 2027; ten problems per round, four rounds; once per weekday, at most five attempts per week, deadline Friday 23:59 EST. Releases and daily limits use midnight EST. Human edits to initially agent-generated algorithms are permitted in Stage 1, but record them as workflow lessons rather than concealing them.
- Autonomous Stage 2 evaluation allows no human intervention. Detailed procedures are expected 1 Feb; final dates listed as Feb 8–14.
- Main track is provisional development target. Offline Python 3.12/3.14, 2 vCPU, 4 GB RAM, 1 GB work disk, no network, published image dependencies, open-source only. Time class 10/60/300 seconds, testing 60. Finish before deadline, even if incumbent is saved. Use official Docker preflight; local execution is not equivalent.
- Main archive is at most 4 MB compressed, 256 MB unpacked, 10,000 members, each released slug its own folder and entry point. Solution JSON is at most 16 MB and contains numeric `objective_value` and schema-defined decisions. A failed public precheck forfeits the whole problem.
- Private instances are never development inputs. The checker recomputes score-relevant objective; no exploitation of scoring artifacts, tolerances or access restrictions. Missing/failed instances receive zero. Each problem has equal weight; retain the best complete round submission, not a per-problem mosaic. Reference score caps at 2; runtime breaks ties. See white paper section 5 for exact definitions. Local scoring utilities cover the instance and round-quality formulas, not time ranking or official acceptance.
- Keep challenge tokens separate from provider keys. No unattended external submission, public release of active code, fabricated record or inferred reviewer approval. The owner approves each external action and specific archive.

## Research contract for bootstrap

Objective: a reproducible, general-purpose environment compatible with the published Main-track CLI and local development.
Assumptions: official rules v3; public test inputs only; independently checked feasibility before score comparison.
Best verified construction: no competition algorithm or official score exists in this checkpoint.
Gap: authenticated official starter setup; practice problem adapters; agent generation/revision with budget; isolated Docker testing; independent tests; blind transfer.
Threshold: repeatable passing public checks, feasible held-out solutions, then defensible score improvement under equal resources. No novelty claim.
Cheapest decisive experiment: synthetic known-answer case with wrong-objective, crash, missing output and checker rejection controls; then one official practice problem.
Audit plan: checker contract separate from solver; compare actual official checker and distinct feasibility/objective reconstruction on small synthetic cases. No independent reviewer has signed off.
Budget/stop: standard library bootstrap only; no model calls or submissions. During later experiments reserve ~20% of compute for alternative operator families; stop at preset limits or three materially distinct failed families.
