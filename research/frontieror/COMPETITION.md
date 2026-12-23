# Competition protocol

Checked 2026-12-23 against the official [FAQ](https://frontieror-challenge.com/faq), [submission flow](https://frontieror-challenge.com/docs/main/submission-flow), [submission format](https://frontieror-challenge.com/docs/main/submission-format), [scoring](https://frontieror-challenge.com/docs/main/scoring), [problems guide](https://frontieror-challenge.com/docs/problems) and [white paper v3, 21 Dec 2026](https://frontieror-challenge.com/white-paper.pdf). Recheck before each submission; the official pages win over this summary.

## Schedule (EST)

| Stage | Dates | Submissions | Who may write code |
| --- | --- | --- | --- |
| Testing | Until 27 Dec 2026, 23:59; registration closes and the track locks then | 4 per day; scores do not count | Workflow only, including every revision |
| Stage 1 | 4–29 Jan 2027: four weekly rounds of ten problems, Monday 00:00 to Friday 23:59 | 1 per weekday, at most 5 per round | Workflow first, then hand edits allowed |
| Stage 2 | 8–14 Feb 2027; detailed rules due 1 Feb | To be announced | Autonomous workflow, no human intervention |

Daily limits reset at 00:00. Testing problems are excluded from Stage 1, and every Stage 1 round includes unseen problems. Record Stage 1 hand edits as workflow lessons.

## Main-track environment

- Python 3.12 or 3.14, chosen per submission. The site defaults to 3.12; **the starter uses 3.14**. Checkers run in 3.12.
- 2 vCPU, 4 GB RAM, 256 processes, no network. The algorithm folder is read-only; only `/work/out` and `/tmp` (64 MB) are writable.
- 10, 60 or 300 seconds per instance; all testing problems have 60. Still running at the limit scores 0 even if a solution was written, so exit a few seconds early.
- Open-source dependencies only; up to 50 extra PyPI packages and 10 KB of requirements.

## Archive and solution

- zip, tar or tar.gz: at most 4 MB, 256 MB unpacked, 10,000 entries, no links. One self-contained `<slug>/solve.py` folder per problem; a missing problem scores 0.
- The solution is one JSON object of at most 16 MB with a numeric `objective_value`. The checker recomputes it and rejects a mismatch.

## Scoring

- Public instances run first. Failing one zeroes the whole problem. Only private instances count.
- A feasible instance scores its ratio to the reference objective, capped at 2; infeasible or failed scores 0.
- Scores average within each problem, then across all released problems. The best complete submission in each round counts, not a mix of several.
- Ties go to lower time used, then the earlier submission.

`frontieror_lab/scoring.py` covers the instance and round formulas only, not time ranking or official acceptance.

## Our rules

- Private instances are never development inputs. No exploiting scoring artifacts, tolerances or access restrictions.
- Challenge tokens stay separate from provider keys, and both stay out of Git, prompts and logs.
- The owner approves each submission and its specific archive. No fabricated records or implied reviewer approval.
- Judge feasibility before objective, and claim improvement only under equal resources. Keep about 20% of compute for alternative methods; stop at the preset budget or after three materially different failed families.

## Next steps

1. Authorize a model budget and provider key.
2. Generate one algorithm end to end, starting with `wang2019_lmts` or `stocksim2026`.
3. Pass `frontieror test --docker` on every public instance.
4. Audit with an independent objective reconstruction on small cases.
5. Extend to all eight problems, then ask the owner about a practice submission before Testing closes.
