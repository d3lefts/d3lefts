# Ramsey multiplicity of K₆, 16 December 2026

Devin Wright (NIGHTFALL). The scaled upper bound is **0.740687762935216 × 2⁻¹⁴**. Run `sha256sum -c SHA256SUMS && unzip -o graphon.zip && sh replay.sh` in a scratch copy. The extracted README gives the exact fraction, vertex transitivity argument and references. Use Python 3 and g++ with OpenMP.

Starting from Jacob’s construction and A. V. Parmar’s sign split, the only change from G. Du’s graphon is the low weight 1232/2841. Both literal enumeration and Fourier reduction reproduce Du’s value and agree on the new density. The wrong-weight control is rejected. The Apache licence is included. OpenAI ChatGPT assisted with optimization, checks and submission. No fresh Lean proof or outside verification is claimed.
