# NIGHTFALL 57b: a sharper exact certificate for Landau's constant

Devin Wright (NIGHTFALL), 16 December 2026 UTC. [Download the ZIP](NIGHTFALL_57b_Landau_0p5220_replay.zip), extract and run `bash replay.sh`. [Replay log](replay.log) and [certificate](certificate.json). Dot (OpenAI) assisted with search, checks and packaging. OpenAI ChatGPT assisted with replay and submission. Devin Wright personally verified the result and supporting information.

The exact conclusion is **\(L\ge 261/500 = 0.5220\)**. This improves the
\(521/1000 = 0.5210\) entry by \(1/1000\). The normalized target inradius
is \(R=261/250\).

## Proof and scope

We keep [Reid Ryo Kawane's](https://zenodo.org/records/25250832) analytic reduction,
which builds on Alex Gu's comparison kernel and the hyperbolic normalization.
In particular, the radial parameters remain \(r=23/25\), \(M_K=26\), and
\(K=529/65000\), and the omitted-point separation remains \(\delta_0=9/25\).
The finite contradiction proves that the normalized domain must have inradius
at least the revised \(R\). For any \(0<s_0<1\), the normalization of
\(f(s_0\mathbb D)\) scales lengths by a factor at most \(2/s_0\), so
\(L_f\ge s_0 R/2\). Taking \(s_0\uparrow1\) proves the displayed
non-strict lower bound. The finite inequalities' strictness is not used to
claim a strict lower bound for the unnormalized constant.

The updated energy thresholds, all verified strictly by both original
coefficient-majorant calculations, are

    T0 = 1473229981 / 1000000000
    T1 = 1481848147 / 1000000000
    T2 = 140081737 / 62500000

The modulus grid is \(1+i/1600\); the angular quadrature uses 4096 bins
per half-circle instead of 2048. Any value summed in the integration is a
step-function minorant of the omitted-point kernel, and its sine and cosine
moments are enclosed using integer intervals. The enclosing modulus uses
the smallest grid point at least the cell's exact outward upper bound;
`grid.py` generalizes this rounding step in the first verifier, which
hardcoded order 800. Kawane's separately written second verifier already
supports the general rational grid and is not modified.

The binary cover was expanded to the revised \(R\) and the corresponding
law-of-cosines \(b\)-bounds were rechecked at every node. We increased the
angular resolution of difficult leaves and made 94 additional binary splits to close the difficult boxes. The rest of the test-center construction and the disjoint-sector
argument are inherited. At every leaf, at least one strict inequality
contradicts the checked radial or Fourier energy upper bound. The whole
2,434-node tree (1,220 certified leaves), including the root cover and its split points, is replayed; this is
not a spot check.

## Replay

Run `./replay.sh` with Python 3.10+ and Bash. The two exact validators run
in parallel using only the standard library. The original Kawane archive
is pinned by SHA-256 and included, so the replay is offline. Only the original
Python sources are extracted; the bundled upstream Lean core is not used
to certify this new bound. Each validator also rejects a tested enlargement
that is inconsistent with the frozen domain certificate.

Neither this new certificate nor the revised bound has outside replay or
a new Lean proof. The upstream archive is redistributed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), with author credit,
original source and provenance retained. AI assistance was used to search,
check and package the new candidate.
