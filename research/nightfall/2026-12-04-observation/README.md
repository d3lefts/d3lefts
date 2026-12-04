# Observation research checkpoint — 2026-12-04

Research owner: Devin J. Wright. This archive preserves the frozen Intrinsic Observation Capacity v7 and the independent successor The Structure of Observation v1/v1.1. AI-assisted mathematical development and review are credited in the manuscripts. Claude originated the free-group localization formulation; the subsequent encoding, spectral bounds and unified manuscript development are documented in the source.

## Status and scope

- IOC v7: owner-directed freeze; supplied AI reviews report no mathematical errors in the reviewed claims. Section 11's new general theory is preserved exactly; no new kernel receipt or comprehensive novelty clearance is asserted here.
- Structure v1: supplied Google and Anthropic reviews report no mathematical errors. v1.1 incorporates their corrections and adds author-side results on effective quotients, the monomial twirl criterion and an explicit nonabelian obstruction. These additions await non-author proof review.
- No Zenodo publication, DOI, or new Lean certificate is asserted by this merge. Existing 13-record publication registry and Generation and Extraction certification branch are left unchanged.
- Exact finite arithmetic controls are not proofs of universal statements.

## Findings index

| Source | Results and dependencies |
|---|---|
| intrinsic-capacity/Observation_Capacity_v7.tex | Classical/quantum induction and entanglement cost; exact Latin-square resource equivalence; localization iff group isotopy; universal commuting-model gap at least 17/256; quantitative stability; order-five spectral lower bound 3(4-sqrt(6))/25 and finite resource upper bound 223/500; multiblock reduction. |
| IOC Section 11 | Subgroup membership criterion in commuting model; finite-index separation criterion in exact finite/spatial models; word-length Chebyshev lower bound; finite presentation encoding; 36-cell BS(2,3) separation; undecidability; convergent full-channel moment SDP hierarchy. No claim of separation from approximate spatial closure. |
| structure/The_Structure_of_Observation_v1.tex | Multipartite subgroup state–instrument equivalence; arbitrary-resource trace-distance frontier; complementary-code Wyner DTC/TC identity and cut-capacity conservation; paired causal ledger; marginal/stabilizer reconstruction; tensor-code exponential recovery and induction separation, operational geometry and opposite restoration cores. |
| structure/The_Structure_of_Observation_v1_1.tex | Effective private-local quotient, abelian-effective complementary observations; exact integer incidence-lattice criterion for fidelity isolation by local monomial twirls; explicit five-party nonabelian obstruction, size 512 versus closure 1024. General LOCC fidelity frontier beyond this criterion remains open. |

## Reproduce

From this directory, with Python 3:

```sh
sha256sum -c SHA256SUMS
python3 -I intrinsic-capacity/check_observation_capacity_v6.py
python3 -I intrinsic-capacity/check_observation_capacity_v6_1.py
python3 -I intrinsic-capacity/check_coset_localization_bs23.py
python3 -I structure/check_structure_of_observation_v1.py
python3 -I structure/check_structure_of_observation_v1_1.py
```

All five checkers returned exit 0 on the local 2026-12-04 replay. The v6.1 checker embeds the rational 25-by-25 certificate behind 223/500; the BS checker independently enumerates all 1296 ordered pairs. The v1 checker enumerates 90 binary subspaces of lengths 1–4, 1224 cut, 1097 partition, 4282 root-coordinate update and 418 stabilizer cases; deeper histories reduce to a shortened code. The v1.1 checker verifies all 262144 subgroup products and the signed 15-term incidence relation.

Each TeX manuscript can be compiled twice with pdflatex -interaction=nonstopmode -halt-on-error from its own directory (standard TeX Live packages). The archived text sources and checkers are byte-identical to the locally recovered originals, as established by Git blob SHA comparison. SHA256SUMS covers transferred text files, not PDFs.

## PDF custody limitation

The connector accepts text but does not expose direct binary upload from the local runtime. Original PDFs and ZIP review packages are not included in this Git checkpoint. The frozen standalone IOC PDF observed in the current session has SHA256 326518f07c44c5dcbb4d6e139f6f1999c091005792cce40d141ea97daf15297a; the historical IOC audit records the separately packaged build hash 6ee40b5861da6b18b8e49fa1b20cc87e6ddc0a754e036033cf1694c0f754feda. Do not conflate these two PDF identities. The source hash is preserved. Structure v1.1 PDF SHA256 7801f97071d46c28ea0551ecef2c85e68f428813930b877a8d69e99935619c1e. The historical source audit files are preserved without alteration.

## Next research gates

Independent proof review of Structure v1.1; unrestricted nonabelian fidelity isolation; exact versus approximate spatial localization; priority clearance; manuscript-to-Lean correspondence and kernel replay. Do not substitute finite checks for proof review or infer publication from source archiving.
