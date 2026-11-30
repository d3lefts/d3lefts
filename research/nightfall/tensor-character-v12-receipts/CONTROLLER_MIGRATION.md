# Receipt-first E2E migration

Controller PR #1272 merged at 69bbcb25ea363278871d8f1376c843085f0a6624. Source branch checkpoint 0728609d7c8298c1def841473aa1cf1baf6bd8a0. All five accepted unit directories and old workflows have identical Git object IDs to their original successful runs. They are declared as legacy receipts, not re-run targets. The two unaccepted units are repaired and replayed under the merged controller. Old workflow branch filters do not match the new branch. No production change.

The manifest is the current set of formalized proof obligations, NOT a claim of full paper coverage. The outstanding theorem dependencies in PROGRESS.json remain authoritative until formalized and verified. New units will be added only for unresolved mathematical statements. The controller automates replay and closure, not theorem discovery.
