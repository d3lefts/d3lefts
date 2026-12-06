# Contributing to NIGHTFALL

NIGHTFALL welcomes mathematical criticism, exact reproduction, source corrections, and research tooling. Human-directed and AI-assisted research is credited transparently. Independent human review is distinct from internal AI review and kernel checking.

## Before changing a claim

- Read [the research corpus](papers/flagship-corpus.json), [claim catalogue](research/catalogue/CLAIMS.json), and original source. Do not duplicate existing proofs or change reviewed statements without authorization.
- Freeze the statement, assumptions, imported premises and source version. Provide checkers, commands, hashes, limitations and negative controls; keep validity, reproducibility, novelty, significance and eligibility separate.
- Preserve historical witnesses, failed attempts, original receipts and author attribution. Corrections must identify affected dependent claims and demote invalid results.
- For computational lemmas, follow the [independent staged differential protocol](research/nightfall/AGENT_VERIFICATION_PROTOCOL.md) and run the original producers separately. Exact output comparison is not a proof of semantics or implementation independence.

## Formal verification

Use the [repository operating instructions](AGENTS.md), [canonical certification guide](docs/CERTIFY.md), [endpoint-first development guide](docs/manuscript-certification-v2.md), [compiler lock](docs/lean-compiler-lock.json), and [receipt-first CI contract](research/nightfall/CI_CONTRACT.md).

Recover original receipts before new compilation. Use the existing pinned GitHub runner, frozen typed endpoints and one coherent manuscript import graph. Never substitute a generic green build for named kernel and axiom checks or reviewed manuscript coverage. No local Lean installation in the research sandbox, duplicate compiler infrastructure, silent pin changes, or new axioms. For scoped Q2 work use the [existing Q2 workflow](.github/workflows/nightfall-q2-consolidated-lean.yml).

## Pull requests

1. Work on a narrow branch and preserve exact source provenance; do not edit another active certification lane.
2. Use the [PR template](.github/pull_request_template.md). Record changes, tests actually run, scope and unresolved review.
3. Run the relevant deterministic checks, then the selected verification workflow. Verify the merged state and deployment where applicable.

```sh
python3 scripts/test_repository_docs.py
python3 scripts/check_research_archive.py --self-test
python3 scripts/check_site.py
```

These commands check metadata, navigation and selected program invariants, not mathematical truth. See the [agent command contract](research/nightfall/agent-operations/COMMAND_CONTRACT_V1.md) for additional reproducible checks. For workflow architecture changes use `python3 scripts/audit_ci_architecture.py --self-test`.

## Review, reuse and reporting

Open a [verification report or source correction](https://github.com/d3lefts/d3lefts/issues/new/choose). Provide the smallest decisive counterexample or reproducible failure, with exact version and scope. Follow the [review protocol](research/nightfall/REVIEW_PROTOCOL.md) and [publication scope](research/nightfall/PUBLICATION_SCOPE.md).

No repository-wide license has been selected. Consult [reuse and rights](research/REUSE_AND_RIGHTS.md) and [citation metadata](CITATION.cff). Public visibility is not blanket redistribution permission. Do not post credentials, private datasets or sensitive security disclosures in public issues.

The [prior detailed contribution guide](https://github.com/d3lefts/d3lefts/blob/5388461480b15aa9f5d1a49cfc31e89d8c82cdc5/CONTRIBUTING.md) preserves historical procedures and specific proof gates; current operating instructions supersede obsolete workflow guidance.
