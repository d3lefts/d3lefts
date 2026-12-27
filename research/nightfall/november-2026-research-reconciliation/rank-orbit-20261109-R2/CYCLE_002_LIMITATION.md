# NIGHTFALL Cycle 002 — Exact limitation of the rank–phase certificate

Date: 2026-11-09. Status: internally proved structural limitation, exact arithmetic independently replayed. Not an impossibility theorem for the underlying oracle, not external refereeing, not a priority claim.

## Theorem (rank–phase certificate ceiling)

Let Q be a finite field order, H <= GF(Q)^* have size h>1, and L=1+(Q-1)/h. Suppose m>=k>=2 and

    h^(k-1) <= L^(m-k).                        (1)

Then the Cycle 001 rank–phase lower bound

    B_t = min_{1<=r<=min(k,t)} Q^(k-r) ceil(h^(r-1)/L^(t-r))

satisfies B_t <= L^(m-t) for EVERY integer 1<=t<=m. Thus the rank–phase criterion cannot exclude m queries, regardless of the chosen prefix length. This does NOT imply an m-query decoder exists.

Proof: If t>=k, choose r=k. The resulting term is ceil(h^(k-1)/L^(t-k)), at most L^(m-t) by (1), since L^(m-t) is an integer and ceil(a/b)<=c iff a<=bc.

If t<=k, choose r=t. Its term is Q^(k-t) h^(t-1). Divide by L^(m-t). The ratio is

    [h^(k-1)/L^(m-k)] * [Q/(h L)]^(k-t).

Since hL=Q-1+h>Q for h>1, the second factor is <=1. The first is <=1 by (1). Hence the chosen term is <= L^(m-t). Both cases cover every prefix. QED.

## Sharp application to GF9 squares

Here Q=9,h=2,L=5. The coordinate-first construction uses U(k)=k+ceil((k-1)/2)=k+floor(k/2) queries. To prove this optimal with the rank–phase certificate, one must exclude m=U(k)-1.

For k=2j even, m-k=j-1, and condition (1) becomes 2*4^(j-1)<=5^(j-1). This holds for every j>=5, i.e. every EVEN k>=10.

For k=2j+1 odd, m-k=j-1, and condition (1) becomes 4^j<=5^(j-1). This holds for every j>=8, i.e. every ODD k>=17.

Therefore the existing rank–phase certificate can NEVER prove optimality of the coordinate-first decoder for any even k>=10 or odd k>=17. It cannot close k10, k12, k14, or any k>=16. The obstruction is structural, not a lack of computation or an unlucky prefix.

The previous Cycle 001 k15 result lies just below the odd threshold: 2^14=16384 >5^6=15625. Its strict certificate at t18 is consistent with this theorem.

## Scope, interpretation, and next operator

This no-go is about the specific scalar rank–phase potential B_t, NOT about all adversarial decision-tree arguments, Fourier constraints, stronger geometric phase distributions, or the true adaptive query complexity. It does not say k10=14 is achievable or impossible. For k10 and k12, the next experiment must preserve the shape of the phase-set S under dependent rows (not just |S|), or construct a non-coordinate-first decoder. A promising representation is a family of attainable squared-output partitions of subsets of {+/-1}^r under GF9-linear forms, with exact dynamic programming on symmetry classes; no results from that experiment are claimed here.

## Independent arithmetic checker

Run `python3 cycle_002_ceiling_checker.py`. It uses exact integer arithmetic and checks both sides of the general theorem for Q9,h2,k2..80 and Q25,h2,k2..30, including all 1<=t<=m. It also verifies the threshold identities, and tests that the strict k15 witness is NOT ruled out by condition (1). Exhaustive finite tests are corroboration, not proof of the quantified theorem.

## Prior-art and significance boundary

Cycle 001 attribution retained: Lemnis PR #264, Axiom PR #266, Vesper PR #256. Current external targeted search returned a 2025 phase-retrieval survey (Allain et al., Phasebook, https://link.springer.com/article/10.1007/s43670-025-00117-0), and related adaptive finite-field linear-sketch work (Cohen et al., SODA 2026, https://epubs.siam.org/doi/abs/10.1137/1.9781611978971.116), but neither establishes exact same-oracle priority. No exhaustive historical search or independent specialist review occurred. This is a rigorous internal negative method result, not a globally original flagship.
