# Repository maintenance

## Canonical workflows

| Purpose | Entry point |
| --- | --- |
| Manuscript Lean certification | [nightfall-certify.yml](../../.github/workflows/nightfall-certify.yml) |
| Website validation | [verify-site.yml](../../.github/workflows/verify-site.yml) |
| Scholarly archive checks | [verify-scholarly-archive.yml](../../.github/workflows/verify-scholarly-archive.yml) |
| Endpoint regression | [nightfall-endpoint-regression.yml](../../.github/workflows/nightfall-endpoint-regression.yml) |

Other source-specific pipelines retain their scoped evidence contracts. Use [the compiler lock](../../docs/lean-compiler-lock.json) and [CI contract](../../research/nightfall/CI_CONTRACT.md). Never retire a live proof dependency to improve workflow counts.

The [December 6 workflow census](../../research/archive/workflows/2026-12-06/manifest.json) records every original workflow blob and the completed one-shot Jensen receipt archival workflow retired with exact bytes preserved. All other definitions require source/dependency/receipt and current-use checks before retirement. Preserve exact paths through immutable history.

## Branch and issue lifecycle

Retire only fully merged, unreferenced topic branches after checking exact ancestry, source custody, active certification selectors and historical branch links. Leave archival refs and incomplete proof branches intact. Close completed tasks with verified evidence; retire historical assignments as not planned rather than claiming the underlying open problem is solved.

## Repository settings

Recommended description: Independent mathematical research, exact computational evidence, and trustworthy AI systems.

Website: https://d3lefts.github.io/d3lefts/

Recommended topics: mathematics, information-theory, quantum-information, lean4, formal-verification, reproducible-research, ai-safety.

Protect main through an administrator-managed ruleset: require pull requests for ordinary changes, prevent force pushes and deletion, and require the applicable CI check after verifying the exact current status-check names. Do not make metadata checks a prerequisite to running Lean or require unrelated specialized workflows for every PR. Reuse [rights policy](../../research/REUSE_AND_RIGHTS.md); no new licenses are granted.
