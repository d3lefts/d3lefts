# Branch to Find, Magic to Hide — revision v2.1 (2026-12-10)

Scope: author-directed revision of the manuscript and its finite verification material. This is not a review, a novelty decision or a Lean certification; it does not touch the certification lane `cert/branch-magic-20261210`.

## Provenance

| Item | Path | SHA-256 |
|---|---|---|
| Original PDF (author's 32-page version, Theorems A–M) | `manuscript/original/Branch_to_Find_Magic_to_Hide_original.pdf` | `d19e0d1890e602c97e826ba4473f876a61d4aa3c1a0f518223476a943b462944` |
| Source reconstructed from that PDF (no edits) | `manuscript/reconstructed/Branch_to_Find_Magic_to_Hide_reconstructed_v1.tex` | `b3cc2aacaf7e074da756935225012e2bf9d9eddb61e7af4f024cd1c68070e3ea` |
| Revised source (v2.1) | `manuscript/Branch_to_Find_Magic_to_Hide_v2.tex` | `df4d04a57282825311c7c4db221e975416dc364285ec8f9f8a574cd075613639` |
| Revised PDF (v2.1) | `manuscript/Branch_to_Find_Magic_to_Hide_v2.pdf` | `3a404a7bdc4dd93c37be359e9b019a5dcea6a7b5c73ff517ac017529ee97ee33` |

The TeX source of the original PDF was not in the repository (the 2026-12-09 snapshot is an earlier A–L version without the synchronization and T-count results). The source here was **reconstructed from the PDF** and checked word by word: `manuscript/reconstructed/word_diff.py` compares the `pdftotext` output of the original and of the compiled reconstruction (21,678 vs 21,680 words, ratio 0.991). The 93 remaining entries in `word_diff_vs_original.txt` are reading-order artifacts of tables and displayed equations, line-break hyphenation and spacing. If the author's own `.tex` surfaces, the edits listed in `CHANGES.md` should be ported to it, and it should replace the reconstruction.

## Verification

```sh
python3 verify_all.py            # 8 standard-library checks, a few seconds
python3 verify_all.py --sweep    # adds the Section 15 sweep replay (needs numpy, sympy)
python3 verify_all.py --logs logs
```

| Script | Covers | Origin |
|---|---|---|
| `checks/seed_check.py` | Thms 13.1, 13.3 | verbatim from `2026-12-09-branch-magic/manuscript/verify_all.py` |
| `checks/sync_check.py` | Thm 14.2 hypotheses, Cor 14.3 for E_2, Lemma 14.1 (275 random forms) | new |
| `checks/t_count_check.py` | Thm 13.4 (witness, Z_8 equations, exhaustive lower bound) | new |
| `checks/check_table2_rows.py` | Table 2 finite rows: h_D, cr D, h_eta, Q_Cl | new |
| `checks/check_small_codes.py` | Table 2 (independent), Prop 16.3 for m = 3, 4, 5 | verbatim, as above |
| `checks/check_distinction_strict_gaps.py` | Thm 12.1, Thm 12.3 at t = 1 | verbatim, as above |
| `checks/check_topology_frontier.py` | Example 7.3 | verbatim, as above |
| `checks/check_observation_transport.py` | Lemma 18.1, Table 5 | verbatim, as above |
| `checks/check_code_sweep.py` | Section 15 sweep, Table 4 | verbatim, as above |

All nine passed on Python 3.13 (logs in `logs/`, 12.3 s in total with `--sweep`). The new checks were cross-checked against separate slower implementations (Q_Cl of C_9 and E_1 by direct max–min; Lemma 14.1 counts for m ≤ 3 by explicit bilinear evaluation).

Not rechecked by any script: the analytic statements of Part I, the families E_t (t ≥ 2) and E_m (m ≥ 3), which rest on Lemma 12.2 and Theorem 14.2, the inductive steps of Theorem 18.2, and the random pair-system trials of Section 15. The random Lemma 14.1 tests are regression checks; the universal statement rests on the cycle cancellation in its proof.

## Certificate bundle and archive DOI

`python3 make_bundle.py` writes `branch-magic-v2.1-certificates.zip` and `MANIFEST.sha256` (byte-reproducible). Upload that zip to the archive.


Appendix A prints `\ArchiveDOI`, currently "(to be assigned)". Once the DOI exists, set the macro in the preamble of `Branch_to_Find_Magic_to_Hide_v2.tex` and rebuild.

See `CHANGES.md` for every edit against the original PDF.
