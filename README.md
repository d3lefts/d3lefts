# NIGHTFALL Research Protocol

Independent research in information theory, mathematics, and trustworthy AI systems.

Directed by **Devin J. Wright** · Human-led, AI-assisted

[Research website](https://d3lefts.github.io/d3lefts/) · [Publications](https://zenodo.org/communities/nightfall-research/records) · [Mathematical results](https://d3lefts.github.io/d3lefts/mathematical-results.html) · [Research engineering](https://d3lefts.github.io/d3lefts/engineering.html)

[![Verify research website](https://github.com/d3lefts/d3lefts/actions/workflows/verify-site.yml/badge.svg)](https://github.com/d3lefts/d3lefts/actions/workflows/verify-site.yml)

## Research

NIGHTFALL investigates how information is generated, represented, observed, and recovered. Its mathematical work spans common information, classical simulation of quantum queries, influence inequalities, adaptive observation, phase retrieval, and tensor-code geometry. Related projects develop exact computational certificates and reliable AI-agent evaluation and authorization.

- [Current flagship corpus](papers/flagship-corpus.json) — canonical research roster.
- [Research unification](research/nightfall/FLAGSHIP_UNIFICATION_20261202.md) — connections across the manuscripts and the developing Generation and Extraction synthesis.
- [Paper shelf](papers/README.md) and [publication registry](papers/publications.json) — manuscripts, primary sources, and available publication metadata.

The flagship roster is not a certification ledger. Consult the evidence for each individual manuscript.

## Evidence and reproducibility

| Resource | Purpose |
| --- | --- |
| [Claim catalogue](research/catalogue/README.md) | Statements, dependencies, evidence and open proof gates |
| [Lean certification guide](docs/CERTIFY.md) | Canonical manuscript-level verification workflow |
| [Compiler lock](docs/lean-compiler-lock.json) | Exact Lean and Mathlib versions |
| [Referee desk](research/referee/README.md) | Independent proof review and counterexample reporting |
| [Historical archive](research/archive/README.md) | Exact witnesses, receipts, errata and superseded work |

New manuscript certification uses the [pinned GitHub Actions workflow](.github/workflows/nightfall-certify.yml): source diagnostics, clean kernel replay, named axiom audits, and separately reviewed manuscript coverage. A candidate proof or green component build is not a full manuscript certificate. Publication, formal verification, independent review, and novelty are distinct.

## Repository

| Path | Contents |
| --- | --- |
| [`papers/`](papers/) | Manuscripts and publication records |
| [`research/`](research/README.md) | Research index, original sources and evidence |
| [`research/nightfall/`](research/nightfall/) | Working research and original proof packages |
| [`docs/`](docs/README.md) | Research website and verification documentation |
| [`scripts/`](scripts/) · [`tests/`](tests/) | Exact checkers and regression tests |

Run a documentation and archive smoke check from the repository root:

```sh
python3 scripts/test_repository_docs.py
python3 scripts/check_research_archive.py --self-test
```

These checks verify documentation and scoped evidence metadata, not mathematical truth.

## Contributing and citation

Independent replication, counterexamples, and attribution corrections are welcome. See [Contributing](CONTRIBUTING.md), [repository operating instructions](AGENTS.md), and [citation metadata](CITATION.cff).

There is no repository-wide license. Consult the [reuse and rights policy](research/REUSE_AND_RIGHTS.md) before reusing materials.

<details>
<summary>Historical evidence scope</summary>

The frozen 40 curated records, 11 Proof Passports, and five internally designated finite or bounded findings are historical classifications, not a count of externally refereed theorems. Historical Lean 4.35.0 receipts retain their original source and compiler scope. The [previous README](https://github.com/d3lefts/d3lefts/blob/08595f778f90b753d4bef561e6f18cec3be40d17/README.md) preserves the dated research checkpoints.

</details>
