# The Cost of Determination · Volume I · Revision 4

Devin J. Wright · NIGHTFALL Research · 28 December 2026

The PDF attachment contains the TeX source, offline verification programs, inputs and expected outputs. Extract it to its own directory. The extracted tree is self-contained for the finite replay and for rebuilding the attachment.

With Bash, GNU coreutils, Python 3.12 or later, the packages in requirements.txt, Node.js and g++ with C++17 support, run the following from the extracted directory.

~~~sh
sha256sum -c --quiet SHA256SUMS
bash verify.sh
python3 -B audit_revision.py | diff -u audit_revision.log -
~~~

The following commands repeat the C++ checks with undefined-behavior sanitization and build the book with pdfLaTeX. See paper/layout.tex for the TeX package list. The PDF carries a copy of this same attachment. The SHA-256 printed in Appendix G identifies these ZIP bytes.

~~~sh
CHECK_UB=1 bash verify.sh
bash build.sh
~~~

Ten preliminary checks precede eight stages. The additional audit tests all three-price vectors on the cover and the signs in the graph example. A single stage can be selected with e.g. `bash verify.sh proofs`. Appendix G describes proof dependencies and diagnostic examples. The two external arithmetic sources can additionally be checked by setting ABC_LEAN_SOURCE to the checkout identified in Section 14. This compares source bytes and statements only. Neither the external Lean build nor verification of the analytic arguments is part of the replay.

## Polynomial certificates

Run bash verify.sh polynomials for the polynomial stage and the common preliminary checks. This includes the direct plane ranks through six coefficients. For only the lower and upper identities in Appendix H run bash verify/edits/verify.sh core. Import certificate from lift.py in verify/edits to evaluate an example on rational nodes.

The full replay compares elimination with a second determination by interpolation where the dimensions overlap. The lower-bound verification instead evaluates an integer identity over a finite simplex. The upper-bound verification uses integer polynomial identities. The estimates for arbitrary orders rely on the arguments in H.22–H.27.

The search for integer coefficients is optional. See verify/edits/discovery/README.md for reconstruction. To regenerate the large dual witnesses, copy verify/edits to a temporary directory and run python3 -B make_wide.py there. Compare the resulting wide.json with the original. The corruption tests intentionally change coefficients in memory and require the changed identities to fail.

## Paired tests

The extensions stage includes the six-label calculation in Proposition 23.5. From the attachment root, run the following to check it separately.

~~~sh
python3 -B verify/extensions/six.py | diff -u verify/extensions/six.log -
~~~

The test enumerates the purchased subsets, every way of sharing a single mode among the six labels up to renaming, and the exact probabilities for every feature of size one or two. It also checks the incidence plate and the two-quartet realization.
