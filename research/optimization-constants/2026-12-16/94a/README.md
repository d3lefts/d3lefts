# Online bin packing, 16 December 2026

Devin Wright (NIGHTFALL). The proposed asymptotic upper bound is **156920580001/100000000000 = 1.56920580001**. This changes shares and dual prices in WU V6-C. The arbitrary-real-input reduction and additive allowance of 7,919 bins are inherited. The extracted README explains the transfer and credits WU, Will Kirschenman, Yang Song and Karyamsetty Martin.

Check with `sha256sum -c SHA256SUMS`. Extract the archive into an empty directory. Check out [WU’s repository](https://github.com/deletfsi/c94-online-bin-packing/tree/7fb098dcc2a09a6dd4c75fe4125a3888adafb3ee/v6) at commit `7fb098dcc2a09a6dd4c75fe4125a3888adafb3ee` and run `bash replay.sh /absolute/path/to/c94-online-bin-packing/v6` in the extracted directory. Requires Python 3, GCC and GMP. The deliberately corrupted charge should print a row 0 failure before the final PASS.

OpenAI ChatGPT assisted with search, certificate preparation, replay and submission. No fresh Lean build or external verification is claimed.
