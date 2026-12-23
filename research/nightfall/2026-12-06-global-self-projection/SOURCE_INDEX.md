# Companion source custody (2026-12-06)

All four manuscript citations are contextual, not proof dependencies. The cited commit is a snapshot containing the listed files, not a claim that they were introduced by that commit. Checked through the repository connector at main head `0d12acf8f456caa7aecffd6d870156a412825c70`.

| Reference | Exact artifact | Git blob SHA-1 | Scope |
|---|---|---|---|
| [25], historical checkpoint | [Generation and Extraction v5 proof checkpoint](https://github.com/d3lefts/d3lefts/blob/0d12acf8f456caa7aecffd6d870156a412825c70/research/nightfall/2026-12-02-generation-extraction-checkpoint/README.md) | `16a0df535dfe763c5f65a7731e8810fc007de634` | Digest only; full v5 TeX and PDF absent from checkpoint. |
| [26] | [Geometry Before Coherence v4.1](https://github.com/d3lefts/d3lefts/blob/0d12acf8f456caa7aecffd6d870156a412825c70/research/nightfall/geometry-before-coherence/manuscript/Geometry_Before_Coherence_v4.1.tex) | `b95c663e0d6ccb72b5a235cdf0d576ce33751834` | Full TeX; initial formalization is not a full manuscript certificate. |
| [27] | [Intrinsic Observation Capacity v7](https://github.com/d3lefts/d3lefts/blob/0d12acf8f456caa7aecffd6d870156a412825c70/research/nightfall/2026-12-04-observation/intrinsic-capacity/Observation_Capacity_v7.tex) | `6db9297e6896afecbe23cacb63691aaf273e2197` | Full TeX; archive records AI reviews, not a new kernel receipt. |
| [33] | [The Structure of Observation v1.1](https://github.com/d3lefts/d3lefts/blob/0d12acf8f456caa7aecffd6d870156a412825c70/research/nightfall/2026-12-04-observation/structure/The_Structure_of_Observation_v1_1.tex) | `1bc112f572e78f989296861f34deff60bc9524fd` | Full TeX; author-side additions await non-author proof review. |
| Separate lineage, not [33] | [December 5 causal information ledger](https://github.com/d3lefts/d3lefts/blob/0d12acf8f456caa7aecffd6d870156a412825c70/research/nightfall/2026-12-05-general-causal-ledger/README.md) | `1ae7790b69ef7a93d98fd7d1559a70d086a6d3d5` | Names the 35-page Observation v5 as its base; not the v1.1 TeX cited above. |

## Corrected supplied companions

[25] cites *Generation and Extraction in Classical Simulation of Quantum Queries*, v6 (2 December 2026). The author-supplied 75-page PDF renders the LaTeX source as text, rather than a typeset manuscript. Sections 7–8 contain the common-component decomposition, block-product extension of the residual potential, and overlap identities. The uploaded bytes are preserved unchanged. The earlier v5 checkpoint is still a digest; neither original v5 PDF nor original TeX is recovered. The v6 rendering is not a byte-identical substitute for v5.

The two split v1.0 manuscripts, both identified internally as split from Observation v10.0, are also preserved as contextual companions, not substitutions for v6, Structure v1.1, or the Observation v5 ledger base. The split classical manuscript contains the relevant affine-support and component results (Lemma 2.1, Eq. 2.2, Theorem 2.3); the split quantum manuscript studies adaptive local gate cost and also contains the affine-support lemma (Lemma 2.1). No proof in Global Self-Projection depends on any of these manuscripts.

| Included file | SHA-256 |
|---|---|
| `companions/Generation_and_Extraction_v6_source_rendering.pdf` | `30ea043156c51b8650622a23c8083153676df840b38455413c83bc55482417c2` |
| `companions/Generation_and_Extraction_of_Correlated_Information_v1.0.pdf` | `3099af54238179c38075d1de7c3e87a62146bee9f8115c1bdaaffa9973b40e4d` |
| `companions/Gate_Cost_of_Accessing_Entanglement_v1.0.pdf` | `95fef21a10d978ad6b5c39d84e97f55e8315d36eb58820e7943878193fc2a158` |

The GE v5 digest reports PDF SHA-256 `8914c78a4bf5e08ab7365017364c2b79e81e018d4fac5e75408c0bf428eaf6f0` and TeX SHA-256 `1d155bd4fb53ed40b91086f761112b4ae799783d10e1a1e5f8cec63b4979f4cf`. The v6 upload preserves later source content, not those exact bytes. No new independent review or Lean replay is asserted.
