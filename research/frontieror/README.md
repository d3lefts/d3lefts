# NIGHTFALL / FrontierOR laboratory

Operations-research competition workspace for the [FrontierOR Challenge](https://frontieror-challenge.com). Status as of 2026-12-23: team NIGHTFALL is on the Main track; the official starter is set up and the testing-stage problems are downloaded locally. One algorithm exists locally, for `wang2019_lmts`; nothing has been submitted.

**This repository is public.** Algorithms, downloaded data, credentials, prompts, logs, archives and strategy notes stay in the ignored `.local/` or a separately authorized private repository. Git ignore is not a security boundary: inspect every staged diff.

## Setup

Needs [uv](https://docs.astral.sh/uv/), macOS or Linux, and an account on the challenge site. From the repository root:

```sh
cd research/frontieror
python3 -m unittest discover -s tests -v    # Python 3.12 or later
python3 -m frontieror_lab.lab init          # creates .local/
git clone https://github.com/Alpha-Z-Pte-Ltd/frontieror-challenge-starter.git .local/starter/official
cd .local/starter/official
git checkout 5ba3093645b17d9994fcc24e4990073f5809392b    # version used on 2026-12-23
uv run frontieror init
```

`frontieror` is the organizers' command and runs only from the starter folder. `init`:

- prints a link and code to approve in the browser. Each sign-in **replaces the account's previous API token**;
- saves the token in the starter's `.env` (ignored by Git, owner-readable only). Never pass it in prompts, logs or commits;
- downloads every problem of the open round into `data/problems/<slug>/`, and builds the Python 3.14 algorithm environment in `.envs/`.

Run it again when a round opens. `.local/` does not survive a temporary cloud container, so a new one needs the whole setup, including the sign-in. Network access is needed to `frontieror-challenge.com`, GitHub and PyPI.

## Testing-stage problems

All have a 60-second limit, a tiny public instance and a published checker.

| Slug | Problem | Goal | Large public instance |
| --- | --- | --- | --- |
| [`barnhart2000`](https://frontieror-challenge.com/problems/barnhart2000) | Origin-destination integer multicommodity flow | min | no |
| [`bodur2017`](https://frontieror-challenge.com/problems/bodur2017) | Stochastic capacitated facility location | min | yes |
| [`cordeau2006`](https://frontieror-challenge.com/problems/cordeau2006) | Dial-a-ride | min | yes |
| [`fischetti1998`](https://frontieror-challenge.com/problems/fischetti1998) | Orienteering | **max** | yes |
| [`hoffman1993`](https://frontieror-challenge.com/problems/hoffman1993) | Airline crew set partitioning | min | no |
| [`nagy2015`](https://frontieror-challenge.com/problems/nagy2015) | Vehicle routing with divisible deliveries and pickups | min | yes |
| [`stocksim2026`](https://frontieror-challenge.com/problems/stocksim2026) | Joint replenishment of perishables | min | no |
| [`wang2019_lmts`](https://frontieror-challenge.com/problems/wang2019_lmts) | Last-mile shuttle routing and scheduling | min | no |

Each problem folder holds `problem.json` (statement and schemas), `instances/` (with time limits in `index.json`) and `checker/feasibility_check.py`.

## Working on a problem

From the starter folder:

```sh
uv run frontieror find-algorithms <slug>    # paid model calls: authorize the budget first
uv run frontieror test <slug>               # time, format and official checker
uv run frontieror test <slug> --docker      # same, under the sandbox's limits
```

Algorithms go in the starter's `algorithms/<slug>/solve.py`. `test` without `--docker` runs them directly on the machine, unisolated; do not run unreviewed generated code that way on a sensitive host. Use `--docker` before any submission.

During Testing the workflow must generate the code **and every revision**; hand edits are not allowed. See [COMPETITION.md](COMPETITION.md).

Submission needs the owner's approval of the specific archive. Nothing here submits.

## Layout

| Path | Function |
| --- | --- |
| `frontieror_lab/` | Local diagnostics, exact score calculations, deterministic ZIP packing. Standard library only |
| `tests/` | Synthetic regression tests; no official data |
| `templates/` | Problem log, operator log and archive allowlist |
| `COMPETITION.md` | Current rules, dates and sources |
| `AGENT_WORKFLOW.md` | Agent design and checker separation |
| `.local/starter/official/` | Official starter: problems, checkers, algorithms |
| `.local/{data,checkers,algorithms,runs,logs,graphs,exports}/` | Private inputs, adapters, evidence and archive candidates |

## Lab utilities

`lab run` records a hashed receipt for one trusted algorithm run. It is not a sandbox. It **cannot call the official checkers directly**; use `frontieror test` for those, or write an adapter:

| | Official checker | `lab run` adapter |
| --- | --- | --- |
| Arguments | `--instance_path`, `--solution_path`, `--result_path` | `--instance`, `--solution`, `--output` |
| Verdict | `feasible` | `accepted` |
| Objective | `computed_objective_value` | `objective_value` |
| Explanation | `violations` (list) | `reason` (text) |

An adapter must not loosen the official tolerance.

```sh
python3 -m frontieror_lab.lab run --trusted-local --slug SLUG \
  --algorithm .local/algorithms/SLUG --instance PATH/instance.json \
  --checker .local/checkers/SLUG.py --seconds 60 \
  --receipt-dir .local/runs/SLUG-trial-001    # new folder every run
```

`lab bundle` packs only the files listed in a manifest based on `templates/bundle-manifest.json` and records SHA-256 hashes. It does not check eligibility or look for secrets.

```sh
python3 -m frontieror_lab.lab bundle --algorithm-root .local/algorithms \
  --manifest .local/logs/bundle-manifest.json --output .local/exports/round.zip
```

## Status

| Item | State |
| --- | --- |
| Team and track | NIGHTFALL, Main track |
| Starter, problems, checkers | Set up locally, 2026-12-23 |
| Official checkers | All eight run and reject an empty solution; no other checks done |
| Docker test | Not run |
| Model provider key and budget | Not configured |
| Algorithms | 1 of 8 (`wang2019_lmts`), local; passes the official checker on its public instance |
| Scores, submissions | None |
| Autonomous Stage 2 workflow | Design only |
