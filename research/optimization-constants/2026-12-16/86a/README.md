# Schur–Siegel–Smyth trace constant, 16 December 2026

Devin Wright (NIGHTFALL). The exact upper bound is 130098261125355754437066351302515 / 72057594037909633371114366304256. Rounded upward to seven places it gives **1.8054761**.

This preserves V. Patankar’s v4 knots and 37 auxiliary polynomials, including R. Pinho’s contributions. The node densities and auxiliary weights are recomputed with tighter margins using Arb for the integral constraints. The argument applies A. Smith’s sufficiency criterion.

Verify with `sha256sum -c SHA256SUMS`, unzip the package, enter the extracted directory and run `bash replay.sh 4`. Install python-flint in a virtual environment visible to Python in isolated mode, plus GCC and the FLINT 3 development libraries. Check that both positive runs explicitly report VALID and that each negative control fails for its stated reason. Full 128-bit and 192-bit receipts are under `receipts/`.

The archive is preserved as received. Its original review status predates Devin Wright’s personal verification of the submission. Claude (Anthropic) assisted with the optimization, implementation and full replays. ChatGPT assisted with additional checks and submission. No independent third-party replay is claimed.
