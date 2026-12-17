# Negative controls

Each tampered automaton below must be rejected. `replay.sh` checks this for both checkers.

| File | Tamper | C checker (`aut check`) | Python checker (`check2.py`) |
| :--- | :--- | :--- | :--- |
| T1_bad_lastbit.txt | add the forbidden end triple (0,1,1) and permutations to the allowed relation | 14 violations | rejected (last-bit triple allowed) |
| T2_drop_triple.txt | remove the reached triple (0,0,4) and permutations | 38 violations | rejected |
| T3_extra_word.txt | add word 0 to edge 0->3 (would raise the rate to 1.5716525) | 27 violations | rejected |
| T4_duplicate_word.txt | repeat one word on edge 0->0 | 3 violations | rejected (duplicate word) |
| T5_moved_word.txt | move one word from edge 0->1 to 0->0 | 57 violations | rejected |

Also rejected:
- the exact certificate with the bound raised by 1e-12 (`check_cert.py`, and in Lean `rate_ineq_ok` fails: `lean-bound-plus-1e-12.log`);
- T3 with its own (valid) rate certificate, compiled into the Lean project: the kernel `decide` checks in shards 0 and 3 fail (`lean-T3-extra-word.log`).
