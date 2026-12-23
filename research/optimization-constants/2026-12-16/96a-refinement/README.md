# 96a: one signed multiplier change
Proposed strict upper bound **0.3383996**.
The largest exact root of the revised affine rows is
66173865804778287189/195549479978044559375 = 0.338399599999999997516... .
The corresponding root for [#991](https://github.com/teorth/optimizationproblems/pull/991)
is 22057955268259429063/65183142424486630625 = 0.33839969120563848147... .
Exact improvement: about 9.12056e-8.

Starting from [Tiruviluamala's pinned certificate](https://github.com/theslyprofessor/caccetta-haggkvist-c96a/tree/9fe1c325f1efee17faaf3cd1c4adaeb6e888c052),
add 21081833867 to the signed out-regularity multiplier at zero-based
index 162. Such identities are zero on the out-regular input, so their
coefficients are allowed either sign. Set the claim threshold to
845999/2500000. No PSD blocks, induction weights, feedback-arc cones,
or other parameters changed. The only analytic framework used is the
existing affine-monotone F6/CKLS certificate.

Run `bash replay.sh`, or offline `bash replay.sh /path/to/pinned-checkout`.
The wrapper hash-checks all four pinned input files and compares both
certificates in the same exact run. It scans all 6,583 graph rows,
checks every slope is strictly negative, evaluates the maximal exact
root before and after, checks 43 positive blocks and 242 cones, and
runs three graphon stress tests and six existing negative controls.
There is no new Lean proof or human outside replay.
Credits: Chucheng Xiang for the order-6 framework and source, Nakul
Tiruviluamala for #991, and the CKLS authors for the feedback-arc bound.
AI-assisted.

Devin Wright (NIGHTFALL), 16 December 2026. Dot (OpenAI ChatGPT) assisted with the refinement, code and documentation. ChatGPT also assisted with replay and submission. Devin Wright reviewed the result and supporting information. Third-party replay is welcome. Run the Python checks with assertions enabled.
