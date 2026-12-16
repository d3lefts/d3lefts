# 93a: a certified upper bound of 0.30330496479969

**Claim.** For the one-dimensional positive sign uncertainty constant,
`C_93 = A_+(1)^2 ≤ 30330496479969/100000000000000 = 0.30330496479969`.
The previous listed candidate of 0.3033145476 is larger by exactly
0.00000958280031. No formal Lean proof or outside replay is claimed here.

## Witness and proof

Write `g` for Sonny's 3,267-pair Gaussian witness at commit
[1b84cb3b7dacdd248717bb290ca3efce13571b41](https://github.com/SonnyChecksIn/sign-uncertainty-upper-bound-93a/tree/1b84cb3b7dacdd248717bb290ca3efce13571b41).
The file in `upstream/` is byte-for-byte the published input. Only the two
bound/radius fields change in the derived retarget file; the coefficients,
widths, shifts and all tail data are unmodified. Sonny's unchanged verifiers
establish `g(x)>0` for `x ≥ R = 86053/156250 = 0.5507392`,
including the analytic tail after 210, and `g(0)<0`.
Every pair is self-Fourier because its real even Gaussian sum is added to
its Fourier transform. We use the kernel exp(-2πixξ).

Let `b = 5507313/10000000`, `k = 32768`, `n = 128`,
and `λ = 353/1000000`. Define
```text
f(x) = Σ[j=-n..n] (1-|j|/(n+1)) exp(-π k² (x-jb)²),
H = f + Fourier(f),
G = g + λ H.
```
The Gaussian transform and the finite sum identity give
```text
Fourier(f)(ξ) =
  exp(-π ξ²/k²) / (k (n+1)) * |Σ[j=0..n] exp(-2πijbξ)|².
```
Both summands of `H` are nonnegative everywhere. The evenness of `f`
implies `Fourier(H) = H`. Thus `G` is a real, even, integrable
self-Fourier Schwartz function and is positive for every `x ≥ R`.

At zero the upper estimate is
```text
G(0) ≤ g(0) + λ (1 + 2n exp(-π k² b²) + (n+1)/k) < 0.
```
This uses the exact Fourier value `(n+1)/k` at zero and bounds all
noncentral Gaussians there by the first translated one.

On the short bridge `[b,R]` the lower estimate is
```text
G(x) ≥ g(x) + λ n/(n+1) exp(-π k² (x-b)²) > 0.
```
The first inequality retains only the Gaussian at +b; all omitted terms
of H are nonnegative. The last inequality is checked with outward-rounded
interval arithmetic: Arb encloses `g'` on each of 32 rational pieces,
then uses `g` at their left endpoints and the Gaussian at their right
endpoints. The separate mpmath interval check uses the mean-value bound
about each of 16 midpoints and the Gaussian at the right endpoints.
Evenness supplies the negative side. Consequently `A(G) ≤ b` and
`A(Fourier(G)) ≤ b`, which gives the stated square bound.

## Replay

On a system with Python 3, python-flint, mpmath, a C compiler, and the
GMP and MPFR development libraries, run `./replay.sh`. For separate paths,
run `./replay.sh arb` and `./replay.sh mpfr`.
The first path includes upstream mutation controls and an additional bridge
control attempting a smaller radius. The second uses Sonny's directed-rounding
C/MPFR verifier and the separate Python/mpmath bridge. Both start with the
same pinned rational input. No optimizer, float-observed root, or external
Lean tail is used by the proof.

## Provenance

The construction, tail argument and baseline verifiers are Sonny's, with
upstream attribution preserved in `upstream/README.md` and license files.
The new contribution is the explicit positive Fejer-weighted Gaussian
addition, the smaller radius, and its bridge check. Search, proof drafting and
exact interval checks were AI-assisted; the replay logs are author-side checks.
