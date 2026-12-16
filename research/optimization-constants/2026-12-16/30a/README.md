# 30a · Stanley–Wilf limit for 1324

Devin Wright (NIGHTFALL), 16 December 2026. The upper bound is **strictly below 12.92543**. The quantity bounded between 12.925425959101 and 12.925425959102 is the certificate expression, not the unknown limit.

This uses Reid Ryo Kawane’s [seventh-moment argument and finite-state theorem](https://doi.org/10.5281/zenodo.25244580), building on Gu and the earlier work credited in the enclosed README. We change the weight to 883/1000, increase block depth to 6 and use 65,536 states. The exact comparison is M¹² K¹⁴ < (1292543/100000)¹³ with M = 59106542127/10¹⁰ and K = 2347761859/10⁹.

## Reproduction

Run `bash run.sh` in a checkout of this directory with Python 3.10+, NumPy visible in isolated mode, and GNU coreutils. It verifies the parts, reconstructs the original ZIP in temporary storage, checks the integer inequalities, runs an additional check by pairing predecessor states and tests seven altered inputs. See `replay.log` for the results.

To inspect the proof, optimizer and source tables, run `cat 30a.zip.part* > 30a.zip` and extract the ZIP. From the extracted project directory the following reproduced the certificate byte for byte with NumPy 2.3.5.

```sh
python3 optimizer/build_cert.py optimizer/tables_s6_L16_y883.npz 6 16 79/100 883/1000 rebuilt.json
cmp rebuilt.json certificate/c30a_cert_data_NIGHTFALL.json
```

For the optional Kawane checks, pass the absolute path of his original verification ZIP as the argument to `bash run.sh`. The enclosed preparation notes report both Kawane checks. The submission replay used the two local checks above because the external archive was unavailable. No new Lean proof or third-party replay is claimed.

The original archive predates Devin Wright’s personal review, which is now complete. Claude (Anthropic) assisted with optimization, certificate construction and checking. OpenAI ChatGPT assisted with the additional arithmetic audit, replay and submission.
