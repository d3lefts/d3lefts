# Tensor Character v3.1 — source assembly (2026-11-30)

Exact PDF SHA-256: 3cf21ea7190fcb0fe5bad2b371472aae8f105559ba42a49bd71671b4421beaa5

## Current state

All eleven numbered manuscript results now have candidate Lean paths in this shared environment. This is 11/11 **numbered-result source coverage**, not a certification claim. The 15 new proof modules contain 109 theorem/lemma declarations (static count; excluding the entry point) and no detected explicit sorry/admit/custom-axiom lines. No v3.1 kernel replay has been verified. Compilation errors, incomplete auxiliary bridges, and exact statement mismatches must be repaired against the actual compiler diagnostics.

The latest inherited v2.1 source refresh recovered anchored cover, small-order pattern counting, quantum endpoints, and robust Wyner/tensor separation. New v3.1 source expands the pattern bound to all degrees with actual Bell partitions, adds a split-chain binomial lower construction with identity probes and a bridge to the recursive tensor model, proves the two-sided depth exponent, instantiates the projection and risk terminal, and provides the quantum and shift paths. This is one coherent environment, not separate Lake projects.

## Replay

`project/TC31Main.lean` imports the candidate closure. `TC31_REPLAY_UNIT.json` contains the existing pinned source runner's exact unit configuration. On the established GitHub runner, after the existing pinned setup:

```sh
python3 scripts/nightfall_source_replay.py --out "$RUNNER_TEMP/tc31" --unit "$(cat research/nightfall/tensor-character-v21-e2e/TC31_REPLAY_UNIT.json)"
```

Do not install a local Lean compiler or alter the pin. No new workflow or rerun of v2.1 was requested or initiated. Do not count green conditional lemmas as full coverage.

## Audit

`TC31_SOURCE_MAP.json` lists every numbered result and its candidate endpoints. Prior to certification, independently match their full types to the exact PDF; in particular verify full-cube norm scaling (including the zero norm case), primitive-subspace image equality, the upper/lower bound common-model correspondence, exact probability normalization, degree-zero transfer, and the imported Wyner general-auxiliary statement. The normalized norm estimate plus scaling is the intended general bound. The manuscript remains unchanged.

After successful actual replay, record the exact source SHA, compiler and Mathlib pins, named kernel/axiom output and reviewed inventory. Until that happens, status is candidate source, not E2E-ready or certified.
