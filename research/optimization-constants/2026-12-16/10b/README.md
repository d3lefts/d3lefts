# Complex Grothendieck constant, 16 December 2026

Devin Wright (NIGHTFALL). Upper bound **1.404897927535**. Run `sha256sum -c SHA256SUMS && unzip -o mixture.zip && python3 replay.py` in a scratch copy. The extracted README details the proof dependencies and dual certificate. The negative control `python3 replay.py --negative` must exit with “claimed constant rejected”.

The changed ten rational weights retain G. Du’s Gaussian branches and master estimate, building on Heilman, Jones, Malavolta and Haagerup. The inherited Lean sources are credited in the archive and retain their CC BY-NC-SA 4.0 licence. The arithmetic replay checks exact products and outward dyadic rounding. It assumes Du’s branch theorems. No fresh Lean build or third-party review is claimed. OpenAI ChatGPT assisted with the search, checks and submission.
