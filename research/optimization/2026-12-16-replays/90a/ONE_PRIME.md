# 90a: exclude a minimum modulus of 13099
Proposed bound C_90 <= 13098, via the existing exact K=13100 cutoff
certificate plus a one-prime perturbation. This route does not presuppose
that a literal retarget of the whole verifier succeeds.

Source: [Sonny's pinned proof and exact certificate](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/tree/1114c5b51b0cd78d1145a5005fed5047445457e1), reported on [Tao 90a](https://teorth.github.io/optimizationproblems/constants/90a.html).
Use the exact upper endpoint U from that pinned K=13100 MPFR replay;
the new checker independently rebuilds the Shearer normalization Q from
the cutoff and checks the rational calculation which follows.

Assume a distinct cover whose minimum modulus is at least p=13099, a
prime. It must include a class modulo p or the old result already gives
a contradiction. Delete this one class, and retain the original ambient
LCM (including p). The reduced family has all moduli >=13100. Form its
distorted measure as in Sonny's PROOF.md, lines 39–45 and 62–69,
conditioned on avoiding the small-prime classes. The omitted class is
at p>31 so it does not affect that conditioning.

Corollary 3.2, specifically the normalized inequality on line 191
before the covering contradiction, and the bound on its weighted
numerator in Section 4.3 lines 226–244, give total mass of the remaining
classes at most (U-I0)/Q, where I0=1-Q. These comparison bounds do not
require the reduced family to cover. Later stages preserve the marginals
of the earlier stages. At stage p all fibre densities are at most
c_p=1/(1-delta_p), on the removed class as well as elsewhere: this follows
immediately from the two cases defining the transition kernel. The removed
class occupies exactly 1/p of each unweighted p-fibre; thus it contributes
at most c_p/p. Distinctness allows at most one such class. Since the
original family covered, the union bound forces
1 <= (U-I0)/Q + c_p/p, i.e. 1 <= U+Q*c_p/p. The latter is strictly below
0.999995469411502 by the exact calculation in one_prime.py.

Run `python3 -W error one_prime.py`. Pass the pinned source directory
as an optional first argument to verify the published receipt and
distortion parameter against the inputs. The calculation is independent
of the separate full retarget check; it inherits the already recorded
K=13100 seven-term estimate and does not independently replay that estimate.
No Lean proof or exterior review of this extension. AI-assisted; nothing filed.
