Download [NIGHTFALL_41b_replay.zip](NIGHTFALL_41b_replay.zip) and extract it before replay. SHA-256 `eb49d1ba8e646ea02034b00873b46c35577ff1b2ff2a231be9280fc834341fce`.

# C41b ≤ 172667/100000 = 1.72667 (ambidextrous moving sofa, upper bound)

**Claim.** C₄₁b ≤ 172667/100000 = 1.72667.

**Prior record** (Tao's optimizationproblems table, `constants/41b.md` at main @ `a04018c`, 15 Dec 2026):
C₄₁b ≤ 4317/2500 = 1.7268 [Feng2026c41b].

**Gain.** 4317/2500 − 172667/100000 = **13/100000 = 1.3·10⁻⁴** (exact).

## What is new and what is inherited

| Part | Status |
|---|---|
| Continuous-motion reduction to the two-angle relaxation (Kirschenman §1–3, Pinho's middle-strip crossing repair) | **Inherited, unchanged.** Unrefereed analytic argument, as on the table. |
| Angles sin α = 705/1217, cos α = 992/1217 (Pinho), turn order L R L R, root box | **Inherited, unchanged** (byte-identical `constraints` and `root_box` to Feng's `cert.json`). |
| Leaf bounds (fattened union U_fat + Brunn–Minkowski tangent bound, Kirschenman §4–5) | **Inherited, unchanged.** Both checkers are run unmodified from pinned commits. |
| Partition | **New.** Feng's 2,914,790-leaf tree is kept; 241,932 of its leaves are bisected further, adding 651,506 midpoint bisections. Result: 7,132,591 nodes, 3,566,296 leaves. Every Feng split is kept (checked by `scripts/side_checks.py`). |
| Threshold T = 172667/100000 | **New.** Side conditions re-checked exactly at this T (strip margins, T² > 2, root still contains every admissible horizontal corner). |

So this is a refinement of Feng's certificate (finer partition, same method). It is not a new proof idea.

**How close this is to the limit of the method.** Random-restart maximisation of the relaxation at Pinho's
angles (Kirschenman's `rsearch`, 4 × 3,000 restarts) gives sup ≈ 1.726663806, attained at
(h₁, x₂, h₂, x₃, h₃, x₄, h₄) ≈ (−0.81545, 0, 1.81545, −0.69387, −0.81545, −0.69387, 1.81545). The new bound is
≈ 6.2·10⁻⁶ above that, so this relaxation has essentially nothing left; further gains need a stronger
relaxation (for example more angles per turn). Changing the angle alone cannot help much: the strip bound
1/sin α ≤ T forces α ≳ 35.39°, and the relaxation's supremum rises with α.

## Checks run (16 Dec 2026, Linux x86-64, GMP 6.3.0)

| Check | Result |
|---|---|
| Checker 1: Feng's `replay/check.py` + Pinho's referee `geometry.c` (C/GMP `mpq_t`, convex-piece U_fat), unmodified @ `237c34e`, clean extraction | **ACCEPT**, 3,566,296 leaves (557,003 U_fat, 3,009,293 joint/arm). Worst leaf #1,804,408, exact bound ≈ 1.7266699999694 < T. 82 s on 4 cores. Exact rational in `receipts/receipt_checker1.json`. |
| Checker 2: Kirschenman's stock `verifier2.c` (C/GMP, inclusion–exclusion U_fat, own JSON/gzip/SHA-256), unmodified @ `621a2b0` | **ACCEPT** (`receipts/verifier2.log`). |
| Exact side conditions (`scripts/side_checks.py`, Python `Fraction`) | OK: T − 1/s = 6047/14100000, T − 1/c = 96847/193750, T² − 2 = 9813892889/10⁸ (all > 0); horizontal-corner margins ≥ 2838239/121700000 ≈ 0.0233. |
| Parent replay first (both checkers on Feng's own certificate, unchanged) | Both ACCEPT; checker 1 reproduces Feng's recorded worst-leaf rational exactly. |
| Negative controls (both checkers) | All rejected: Feng's tree claimed at the new T; truncated tree; the split above the worst leaf undone; our tree claimed at 17266/10000 (below the numerical sup). `receipts/controls.log`. |

Two AI-run checks are not outside review. There is no Lean proof. Nobody outside this team has replayed it.


## Replay (one command)

```sh
bash replay.sh 4        # 4 = worker processes; about 20 minutes on 4 cores
```

It checks `SHA256SUMS`, clones the two upstream repositories at the pinned commits and checks their SHA-256
(`upstream/UPSTREAM_SHA256`), runs the side conditions, both checkers and the four negative controls, and exits 0
only if all pass. Needs git, Python ≥ 3.9, a C11 compiler with `__int128`, GMP and zlib headers.
Offline: set `FENG_REPO=/path/to/clone KIR_REPO=/path/to/clone`.

## Enough of the argument to check by hand

1. **Reduction (inherited).** If the sofa S has area > T then (Kirschenman's Proposition with Pinho's repair) it
   lies in F(p) = H ∩ L(α) ∩ R(β) ∩ L(β) ∩ R(α) for some p in the root box, where H = ℝ×[0,1], β = π/2 − α,
   and L/R are the left/right unit-width corners at those angles, parameterised by outer-corner positions
   p = (h₁, x₂, h₂, x₃, h₃, x₄, h₄) (x₁ = 0 by translation). The strip cases give area ≤ max(1/sin α, 1/cos α,
   √2, 5/3) < T. So it suffices that area F(p) < T for every p in the root box.
2. **Root box (re-checked at the new T).** Heights: L ∈ [−(s+c), 1], R ∈ [0, 1+s+c] (Lemma 2, connectedness).
   Horizontal corners outside the root give overlap of horizontal extents ≤ T (Lemma 3); `side_checks.py`
   prints the needed intervals and their margins.
3. **Finite cover (new tree).** The tree bisects the root box at midpoints; on each leaf box both checkers compute,
   in exact rationals, an upper bound for sup area F over the box (min of the fattened union and the
   Brunn–Minkowski tangent bound summed over the 16 convex arm pieces) and confirm it is < T.

## Files

| Path | What |
|---|---|
| `cert.json`, `tree.bin.gz` | The certificate (Feng's format; only `T`, `T_decimal`, `tree_sha256`, `n_nodes`, `n_leaves` differ from Feng's) |
| `replay.sh` | One-command replay |
| `scripts/side_checks.py` | Exact side conditions + refinement-of-parent check (written by us, following Feng's `audit/side_checks.py`) |
| `scripts/controls.py` | Builds the negative-control certificates |
| `upstream/UPSTREAM_SHA256` | Pinned upstream files and hashes |
| `receipts/` | Output of our runs: checker 1 receipt, verifier2 log, side conditions, controls, parent replay |
| `build/` | How the tree was produced (not needed to verify): `refine.c` walks Feng's tree and bisects any leaf that either exact kernel does not close, choosing the axis with Kirschenman's double-precision `bnb2` bound; `geo_lib.c`, `v2_lib.c`, `bnb_lib.c` are the upstream kernels with a small wrapper appended (MIT notices kept); `merge.py` splices the result |
| `LICENSES/` | MIT texts for Kirschenman's and Pinho's code |

## Licences and credit

- Method, relaxation, reduction, search engine and `verifier2.c`: Will Kirschenman, MIT
  (willk30/optimization-certificates @ `621a2b0`).
- Angle choice, crossing repair and referee kernel `geometry.c`: Ricardo Pinho, MIT
  (rpinho/math-certificates @ `ef20ed5`; vendored in Feng's repo).
- Parent partition, `check.py`, side-condition audit: Kairui Feng (kelvinfkr/tao-41b-certificate-20261207
  @ `237c34e`). That repository has no licence file, so this bundle does not copy Feng's code; `replay.sh`
  fetches it at the pinned commit. Our tree contains Feng's tree as a prefix-preserving refinement.
- New material here (the refined tree, our scripts and text): NIGHTFALL (Devin J. Wright), CC BY 4.0;
  the files in `build/` derived from MIT code stay MIT.
- Independent clean-room replay of Feng's parent certificate: Reid Ryo Kawane [Kaw2026-41b].

## AI assistance

Claude (Anthropic) chose the target, measured the relaxation's supremum, wrote the refiner, produced the
refined partition, ran both checkers, the side conditions and the controls, and wrote this README.

## Submission

Devin Wright (NIGHTFALL), 16 December 2026. Duet (Claude, Anthropic) assisted with partition refinement, side conditions and checker runs. OpenAI ChatGPT assisted with replay and submission. Devin Wright personally reviewed and verified the claims, references and supporting information.
