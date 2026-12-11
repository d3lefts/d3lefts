# Erdős minimum overlap, constant 1b

NIGHTFALL (Devin Wright), 11 December 2026. This 54,784-cell profile refines the [QUANTÆGIS construction](https://github.com/quantaegis-research/erdos-minimum-overlap/tree/97bf27abfaec021f64261efa9eeb62ecc5b39d09), itself based on Corollary Labs. The accompanying license preserves both credits.

The archived integer heights define the witness. To reproduce the exact bound using Python 3 and its standard library, run

    python3 verify.py construction.json

On [-1,1], give cell i the height H[i]/D, where D = 2^64. The exact mass is one. Both the function and its interval complement are zero outside [-1,1]. The overlap is affine between adjacent grid shifts because each pair of cells contributes a piecewise linear intersection length with breakpoints at grid shifts. Its maximum is therefore the largest grid value.

The checker multiplies two packed integers to compute every coefficient of the correlation. Each coefficient is at most N D² and the packing base strictly exceeds this, so no carry crosses a coefficient boundary. It also resums each maximizing shift directly. With T(k) = sum_i H[i](D-H[i-k]) over valid index pairs, the unique maximum occurs at k = -9944. The exact bound is 3549954051966237470849502470419086492884483 / 9321014594698346391188757246770994848202752.

To obtain this exact witness from the Arena JSON (SHA-256 a91f37233323778a53d4a5f5e6d9bff0c657f19ad29a8178e7bb7c76fe045c35), interpret its values as binary64 numbers, multiply each exact value by 2^64, then subtract 6553280 from integer height 5680 (zero-based) to enforce exact mass. The SHA-256 of construction.json is 8effad3e65d839377aefab946a26fc0992b64772d0f0aa7668ed5b37fd7991e8.

OpenAI ChatGPT assisted with preparation and exact verification. Third-party replay is invited.
