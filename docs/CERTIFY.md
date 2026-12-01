# Manuscript Lean certification: one workflow

1. Put the whole manuscript in ONE Lean project: `research/nightfall/<name>/project/*.lean`
   (plain modules, local imports, pinned Mathlib). Reuse existing proven files by copying
   them in; never split a manuscript across separate projects.
2. Write `research/nightfall/<name>/REPLAY_UNIT.json` with `"directory": "research/nightfall/<name>"`,
   `"modules": ["Main"]` (the module importing everything) and `"declarations"`: one named
   endpoint per numbered manuscript result. Endpoint statements must not assume a lemma's
   conclusion as a hypothesis the manuscript does not have.
3. Point `.nightfall/certify.json` at that unit and push to any `cert/<name>` branch.
4. Read the run summary: job `diagnostics` lists EVERY failing module and error in one run
   (cached, so repair rounds take minutes). Fix and push again until it is green.
5. Job `receipt` then runs automatically: fresh uncached replay, leanchecker, named axiom audit,
   fails on `sorryAx`. The `kernel-receipt` artifact is the certificate for that commit.
6. Last, check each endpoint's statement against the PDF (compilation proves the Lean
   statement, not that it matches the manuscript).
