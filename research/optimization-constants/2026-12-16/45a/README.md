# NIGHTFALL 45a: Romanoff upper density below 0.489260965

For the odd integers representable as a prime plus a power of two, the
upper density is **strictly less than 0.489260965**. This corrects down the
prior exact certified endpoint 141020067608644857 / 2^58 =
0.489261643729105497... (check the exact fraction rather than the table's
rounding). The certified reduction from the exact incumbent is
6.79364095980876e-7 or more. No primes are added.

## Replay

Run `./replay.sh` with Python 3.10+, a C++20 compiler and GMP development
headers (e.g. `libgmp-dev`). It is offline and uses about 70 MB of temporary
disk files. It verifies input hashes, runs 288 small rational comparisons,
rebuilds all 400 projected vector laws, counts the conditional base law by
two exact methods, runs the dyadic interval convolution, checks the final
tent sum a second way, and assembles the final exact fraction. A control
rejects 0.4892609643 as an output of this enclosure.

This is a delta certificate: it uses Salavatov's published exact upper
bound on his mod-4 surrogate and the pinned scalar-atom data. It does not
replace Salavatov's analytic reduction or his original certificate.
For an end-to-end replay of that baseline, use the [pinned upstream
instructions](https://github.com/fortunto2/romanoff-c45/tree/bd9add2d05a32980e1ed085638e56b77d14b97b8/certs/c45-51-profile#verify).
The overlay can be replayed independently of the expensive full mod-4
base compression.

## Proof of the correction

Use Salavatov's 24-prime exact base and his 400 vector units, his unchanged
coarsened scalar law `atoms_rest400_17.txt.gz`, and the stated rational
upper normalization κ. A scalar row is the dyadic value h/2^62 with
mass w/2^62; the missing mass is charged 1/2 and never included in the
correction. By Salavatov's successive Jensen merges and outward rounding,
the exact published incumbent is an upper bound on the mod-4 surrogate
with this scalar law, before merging the base and the vector states.

For the base residues at 3 and 5, let E be the event that the residue at
3 rules out a parity and the residue at 5 rules out one of the two
mod-4 classes in the other parity. The event has probability
(2/3)(2/5) = 4/15; exactly one residue class mod 4 can survive. For each
possible surviving class, translation gives the same conditional law for
the remaining independent prime residues. Write p ≤ t for the survivor
counts in its two mod-8 halves. All other base primes are summed over,
with no restrictions, by independent private periods and the shared
index modulo 3; their joint multiplicities are exact integers.
The 399 other vector units now act as scalar factors on both halves.
Write y for their product and x for a scalar-law atom.

Prime 673 has multiplicative order 48 for base 2. Its active phases in
the surviving mod-4 class number 12, six in each mod-8 half. Conditional
on each mod-8 half, Jensen averages only the remaining lift, which kills
a fraction 1/6 of that half. Consequently the argument p+t of the cap
f(s)=min(1/2,s) is multiplied by κxy and adjusted to either
p+t-p/6 or p+t-t/6, with equal probabilities; the mod-4 argument uses
their midpoint. Thus the mod-4 surrogate minus the refined one, at the
fixed p,t,x,y, equals 1/673 times

    max(0, min(κxy[6(p+t)-p]-3, 3-κxy[6(p+t)-t])).

Outside E the proof keeps the original mod-4 surrogate. This change is
valid conditional Jensen, and the displayed gap is nonnegative in every
case, so discarding terms and undercounting their masses can only
underestimate the total gain. This is why no full mod-8 law is needed.

Each unit factor is recovered exactly from the rational grid implied by
the prime orders and verified by counting literal unions of residue
classes. Their product is enclosed with logarithmic bins at 2^-18:
rounded logarithms are checked by alternating Taylor and outward integer
powers, and the integer convolution floors probability masses. Original
scalar atoms and exact base counts are grouped in intervals, using their
true minimum/maximum after outward rounding. For the tent, the engine
uses the lower endpoint on the increasing term and the upper endpoint
on the decreasing term. A separate integer prefix-sum implementation
reproduces the entire correction.

## Provenance

Rustam Salavatov, [S2026c], four-class certificate pinned at
`bd9add2d05a32980e1ed085638e56b77d14b97b8`; it builds on Alexander
LaVerdi's translation-orbit obstruction and the Giraudin averaging
lemma. See [Tao's 45a page](https://teorth.github.io/optimizationproblems/constants/45a.html)
for the references. The bundled upstream data is unchanged and its
license notice is retained. OpenAI ChatGPT (Dot) assisted with the
refinement, implementation and computational verification. No new
Lean proof or third-party replay is claimed.
