# Prime-zeta replay in the v0.2 flagship edition

Fresh downstream build with Lean 4.37.0 (8ace68f13a4e75a6379035dc8cb6366221ca8c1d) against official cached Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. Mathlib itself was not compiled from scratch. The audited declarations use only propext, Classical.choice, Quot.sound. See REPLAY.log. The verifier rejects a deliberately changed residue. This is an AI-assisted author-side formalization, not independent human review.

- ShiftedResidue.lean: shiftedPrimeSeries_residue_bridge connects the literal shifted series to the local residue of its continued normalized derivative.
- FinalLocal.lean: shiftedPrimeSeries_first_strip_model constructs the slit expression with the required derivative.
- ShiftedLocalLift.lean: the local holomorphic lift and its RH-parameter squarefreeness specialization.

Reproduce: install Lean 4.37.0; check out Mathlib at the pinned commit. In that checkout fetch the official dependency cache via lake exe cache get followed by the modules in CACHE_TARGETS.txt. Run bash lean/replay.sh /absolute/path/to/mathlib from the unpacked bundle. The script uses fresh downstream sources, not prebuilt downstream objects. It does not import an external proof of RH or assert a global path of continuation.

Sources: NIGHTFALL November paper statement and derivation at https://github.com/d3lefts/d3lefts/blob/191eb89ab6f9e3a571029ad4d91f140cb86f8ab5/research/nightfall/structural_information/PRIME_ZETA_FIRST_STRIP_BOUNDARY_PAPER_THEOREMS_20261122.md . Classical ordinary prime-zeta source: C.-E. Fröberg, On the prime zeta function, BIT 8 (1968), 187–202, DOI 10.1007/BF01933420. Work's original v0.2 archive was preserved; its Python checker and test log are unchanged.

