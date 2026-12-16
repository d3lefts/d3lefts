# NIGHTFALL 13a: a smaller direct worm cover

Devin Wright (NIGHTFALL), 15 December 2026. [Download the archive](NIGHTFALL_13a_direct_cover_replay.zip), extract and run `bash replay.sh --baseline`. [Fresh replay log](replay.log) and [seven leaf changes](leaf_weights.json). Dot (OpenAI) assisted with optimization, certificate preparation and checks. OpenAI ChatGPT assisted with replay and submission. Devin Wright reviewed and verified the claims, references and supporting information.

Proposed bound: **\(C_{13a}<0.257547688389\)**. The listed bound from Alex Gu is
\(0.257574723012772^*\). No reflections enter the new cover or the proof.

Let K be the intersection of the wedge x ≥ a|y| with x + by ≤ l
and x + cy ≤ r. The exact inputs (the terminating decimals are rational) are:

    a = 0.857173503868105
    b = -0.113361826979818
    c = 0.113360770422655
    l = 0.499925668529600
    r = 0.499992334679088

The side slopes need not be opposite. In Gu's Lemma 1 use
s=b for the left-hand cap and s=c for the right-hand cap. For either s,
k₀=(1+s/a)/2 and k₁=(1−s/a)/2 are positive and express
(1,s)=−k₀(−1,−a)−k₁(−1,a). The point of translation making both
wedge inequalities equalities thus minimizes both cap expressions
simultaneously. Gu's visit-order normalization is independent of the
shape. In the collinear case, x=a/2 and −1/2≤y≤1/2 give a unit segment
because l>(a−b)/2 and r>(a+c)/2. Compactness then gives the result for
whole rectifiable curves as in Gu's Section 8. Strict leaf inequalities
also allow a small uniform shrink, so using open rather than closed
domains does not affect this upper bound.

Put y*=(r−l)/(c−b), x*=l−by*, h₋=l/(a−b), h₊=r/(a+c).
With x*>a|y*| the vertices in order are (0,0), (ah₋,−h₋),
(x*,y*), (ah₊,h₊). The checked area is
[h₋(x*+ay*)+h₊(x*−ay*)]/2. The script checks this exact rational
against the proposed strict bound and Gu's exact area.

I kept Gu's 123 directions, all 2,337 rotation nodes, the 422 right and
607 left chain splits. I replaced the weights and support rows at just seven
leaves, listed by zero-based command index in leaf_weights.json. The smallest
cap intercepts are governed by individual leaves, not by a common scaling
constraint. I optimized the two cap intercepts separately, then retuned the
wedge and let the two cap slopes vary independently. For the seven leaves,
I optimized the linear combinations of the chosen rotation and support
rows, using tangent cuts of the prefix-norm constraints, then rounded the
weights to positive integers. Floating point selected
the parameters only; every assertion in the shipped replay is checked with
rationals or integers. The two replay paths use, respectively, the
fixed-direction prefix bound and the actual-normal height elimination. These
are two certificate checks, not two outside replays.

## Replay

Run `./replay.sh` with Bash, curl, sha256sum and Python 3.10+.
It fetches Gu's original proof and checkers at the pinned revision, verifies
each checksum before running, and prints the exact area and leaf counts.
A negative control checks that moving both caps in by a further 10⁻⁸
fails a leaf inequality.
Use `./replay.sh --baseline` to reproduce Gu's original result as well.
For offline use, materialize the six pinned files in `upstream/` first.
The optimization is not required to replay the proof.

## Attribution

This is a parameter improvement to [Alex Gu's direct quadrilateral
construction](https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/a7dcaf1d16d13f4e0deb49af73783658c23d49c4/moser-worm-cover),
which adapts [Toru Tanaka's mirror-symmetric kite
certificate](https://github.com/truth-mines/moser-worm-direct-cover/tree/8c9f6fe9a80e06eeeb2981d685cf5ade3fc1513c/MoserWormDirectCover).
The fetch includes the original MIT notice for Tanaka's contribution.
Prepared with AI assistance. No new Lean proof or external review is claimed.
