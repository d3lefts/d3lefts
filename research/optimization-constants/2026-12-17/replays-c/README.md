# NIGHTFALL · 17 December 2026 · Optimization certificates

Devin Wright (NIGHTFALL). AI-assisted research and verification, personally reviewed by the author. Independent replay is welcome. The archives retain their preparation-time notes. The 91a reserve is released here. The 102b archive contains the smaller-inflation certificate. The 12a estimates retain the prior baseline dependencies. See the included notes for upstream commits, credits and limitations.

Unpack each ZIP in a separate directory. Run the commands below from the directory containing its README, substituting the pinned upstream checkout paths where indicated.

- **102b** — `bash replay.sh`
- **10c** — `python3 -B replay.py`
- **4b** — `python3 -B replay.py /path/to/sarkozy-c4b`
- **91a** — `python3 -B replay.py /path/to/edit-distance-c91a`
- **12a** — `bash lower/replay_lower.sh` and `python3 -B upper/exact.py /path/to/bhh-tsp-c12a`
- **4c** — `sh replay.sh --controls`

## SHA-256

```
17643d0cbc3cd3f4300a864a6abbb70659d3353ff7dd64a61875b808ac0bb482  102b.zip
cae707b34add3768b6d292a590b646eac08b342103090a7bfa09af8f33c7ff6d  10c.zip
d5b24e0511f6c9ae8c2727a3ba21a4a0cfea188433c7089dc6d1cf3119ace7a8  4b.zip
9f0791596c774ce17c9db484a886d9002090326d2edb02e8423a1a9e0443d9d9  91a.zip
06e8d7c3588f7864a3bc77e5eb6af04f2ad4de1330f68572b833316da07510ab  12a.zip
b539809de05bf94263fd3eefa16371027f8f3907b10684df7f02945d62fc3e37  4c.zip
```
