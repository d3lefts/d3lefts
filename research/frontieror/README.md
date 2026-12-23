# NIGHTFALL / FrontierOR laboratory

Dedicated operations-research competition environment, bootstrap v0.1 (2026-12-22). This public tree contains only reusable infrastructure and templates. **Live competition algorithms, downloaded data, credentials, prompts, evaluation logs, submission archives and strategy notes belong in ignored `.local/` or a separately authorized private repository.** Git ignore is not a security boundary; inspect every staged diff. No competition submission is performed by this environment.

## Quick start

From the repository root:

```sh
cd research/frontieror
python3.12 -m venv .venv
source .venv/bin/activate
python -m unittest discover -s tests -v
python -m frontieror_lab.lab init
```

The local tooling is standard-library-only. Python 3.12 is our provisional target, not an account/track registration decision. The official challenge also offers Python 3.14. Review [official environment versions](https://frontieror-challenge.com/docs/main/submission-format) before every round; do not install unpinned extras for a submission.

### Official integration (requires a registered team and separately configured credentials)

Use the organizers' [starter repository](https://github.com/Alpha-Z-Pte-Ltd/frontieror-challenge-starter) inside the ignored workspace, not a competing upload implementation. Pin its exact commit in the private run log before working; retain upstream rights/attribution. Follow the [example-code guide](https://frontieror-challenge.com/docs/main/example-code). From a fresh initialized workspace:

```sh
git clone https://github.com/Alpha-Z-Pte-Ltd/frontieror-challenge-starter.git .local/starter/official
cd .local/starter/official
git rev-parse HEAD
# The following commands require team authentication / provider setup.
uv run frontieror init
uv run frontieror find-algorithms --docker
uv run frontieror test --docker
```

Do not run the generation step until model budget is authorized/configured. Docker is needed for the official environment test. Review downloaded sources and the starter before execution. The starter handles the problem schema, checker, official sandbox and API; keep it unchanged except for a deliberately versioned agent entry point. Generate first, validate separately, and prepare a single full-round archive. Upload only after the owner authorizes the specific archive/hash; do not automate the upload here. No token in prompts, logs or Git.

### Workspace layout

| Path | Function |
| --- | --- |
| `frontieror_lab/` | Local diagnostic execution, exact reference-score calculations and deterministic ZIP packing |
| `tests/` | Synthetic regression tests and negative controls; no official instance data |
| `templates/` | Private problem intake, operator and experiment records, and archive allowlist |
| `COMPETITION.md` | Dated protocol, sources and status gates |
| `AGENT_WORKFLOW.md` | Agent design and checker separation |
| `.local/starter/official/` | Pinned official development toolkit (local only) |
| `.local/data/`, `.local/checkers/` | Public development problem sources and independent checker adapters, local only |
| `.local/algorithms/<slug>/` | One self-contained algorithm per problem |
| `.local/runs/`, `.local/logs/`, `.local/graphs/` | Immutable evidence, failures, research histories and transferable methods |
| `.local/exports/` | Archive candidates and digest manifests; never commit |

### Local diagnostic (optional; only for trusted code)

The local runner is **not a sandbox**. It does not enforce gVisor, network isolation, memory, process or disk limits and must never run unreviewed model-generated code on a sensitive host. Prefer the official Docker test. For trusted prototypes it enforces a wall-time cutoff, fresh evidence directory, input hashes, finite numeric objective, and a distinct checker CLI; its result is only local diagnostic evidence. The checker adapter takes `--instance`, `--solution`, `--output` and returns JSON with boolean `accepted`, numeric recomputed `objective_value` when accepted, and `reason`. Adapt each actual official checker without weakening its tolerance.

```sh
python -m frontieror_lab.lab run --trusted-local --slug SLUG \
  --algorithm .local/algorithms/SLUG --instance .local/data/instance.json \
  --checker .local/checkers/check.py --seconds 60 \
  --receipt-dir .local/runs/SLUG-trial-001
```

Use a new receipt directory for every run. Never call an adapter verdict independent human review or a leaderboard score.

### Local archive preview

Copy and fill `templates/bundle-manifest.json` with the exact released slugs and intended member paths. Check complete round coverage against the official roster. The packer includes only explicitly named files, rejects unsafe paths, links and size-limit violations, and records SHA-256. It deliberately does not establish eligibility, check file contents for secrets, or submit anything.

```sh
python -m frontieror_lab.lab bundle --algorithm-root .local/algorithms \
  --manifest .local/logs/bundle-manifest.json --output .local/exports/round.zip \
  > .local/exports/round-receipt.json
```

Every algorithm folder needs a standalone `solve.py`; copy shared runtime components into each folder explicitly. Official tool output and portal preview remain authoritative. Keep the archive immutable after review.

## Readiness

- Local infrastructure: bootstrap and synthetic tests only.
- Team registration, track choice, provider token, official starter clone, Docker replay and practice submissions: pending.
- Two practice problems: [shuttle scheduling](https://frontieror-challenge.com/problems/wang2019_lmts) and [perishable inventory](https://frontieror-challenge.com/problems/stocksim2026). Neither has an implemented or verified NIGHTFALL candidate here.
- Stage 2 model-driven autonomous workflow: design contract only; implementation and end-to-end blind tests remain open.

No new mathematics or competitive record is asserted.
