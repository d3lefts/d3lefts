# aimar00 — OpenFrontier-10K
External dataset intake · 2026-12-26 Central / 2026-12-27 UTC

[Hugging Face dataset](https://huggingface.co/datasets/aimar00/OpenFrontier-10K), pinned to [revision 9464ec5b173d51d2e70ed96beaaa9b1373d043de](https://huggingface.co/datasets/aimar00/OpenFrontier-10K/tree/9464ec5b173d51d2e70ed96beaaa9b1373d043de), last modified 26 December at 23:28:52 UTC; card v1.1.1. Public, ungated, four Parquet configurations. The packaging/curation license is MIT according to the card; upstream prompts retain original attribution and license. Do not infer that all individual records or reasoning artifacts can be redistributed without reviewing those sources.

## Independent metadata and integrity audit

Retrieved the four Parquet files at the pinned revision (112,730,455 bytes total). Inspected only metadata/labels and content hashes for the preference filtering check; no source rows or model traces reproduced. The [metadata checker](check_openfrontier_metadata.py) and [aggregate JSON receipt](openfrontier_metadata_20261227.json) preserve the workflow and exact file SHA-256 values.

| Configuration | Physical rows | Independently checked |
|---|---:|---|
| default | 10,051 | All unique IDs; all verified flags true; 11 domains, 143 source labels, four models; 73,483,338 reported output tokens. |
| preferences | 1,064 | 422 infrastructure-error labels, 642 non-infrastructure labels. |
| preferences_clean | 642 | Exact multiset match to the 642 non-infrastructure records after excluding IDs and the infrastructure flag; IDs were reindexed. |
| rollouts | 2,084 | 722 groups; 704 reward 1, 1,086 reward 0, 294 reward −0.5; zero pass/reward-1 disagreements. |

The total 13,841 counts physical rows across configs and includes the repeated clean-preference content; it is not a count of distinct training tasks. Default domain and teacher counts agree with the card. Of the clean preferences, 240 have a loop-detected reason; 184 mathematical mismatch and 38 numeric mismatch reasons total 222 (34.6%), which the current card explicitly recommends excluding pending its equivalence cleanup.

The card distinguishes 2,542 model-generated derivations from 7,249 provider-returned summary records and 260 direct answers without reasoning. That is a source-reported provenance classification, not an independently established fact about hidden computation. The repository says it applies domain-specific programmatic checks and decontamination, but reports no downstream benchmark evaluation; true metadata flags are not independent proof of answer correctness. This audit does not establish all upstream rights, actual teacher provenance, benchmark absence, reward validity, or post-training improvement.

## Transfer to NIGHTFALL

The promising contribution is the evaluation discipline, rather than the dataset's size or author-labeled verification. Preserve independently checked task outcomes, distinguish infrastructure failures from actual algorithm errors, and keep repeated rollouts grouped by the underlying input so model selection comparisons are not inflated by counting dependent attempts as independent observations.

This is a useful template for our resource and certificate calculus: let an attempted realization be (task, candidate, checker, cost ledger, outcome). A deterministic verifier's acceptance applies to the declared observed target and admissibility contract, not all external properties of the program. Distinguish verifier coverage from semantic correctness, and separate cost of generating a candidate from its later execution and certification cost. When comparing discovery operators, freeze the evaluation contract and hold out task families, record invalid, timed-out, missing-dependency and successful trials, and include independently replayable exact witnesses where possible. In particular, a clean preference label can still encode a disputed answer-equivalence judgment; don't turn it into a proof of correctness or policy advantage. The dataset is a training-corpus input, not an uncontaminated independent evaluation suite for NIGHTFALL.

No training performed and no raw prompts, responses, completions, exploit examples, or dataset files copied into the research repository. The aggregate audit and reproducible metadata-only checker are the archived intake.
