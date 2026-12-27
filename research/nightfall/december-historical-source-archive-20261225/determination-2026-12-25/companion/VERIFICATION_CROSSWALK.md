# Technical companion source crosswalk

The core is the 112-page manuscript and retains its proofs, references and certification claims; these claims do not extend to new extracts. New chapters retain supplied source proofs and citations. No fresh Lean replay is represented here.

- phasefinite: Exact_Adaptive_Phase_Retrieval_publication_source.zip; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24521007
- phasereal: nightfall_phase_retrieval_v7.tex; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24518260
- q2: nightfall_q2_v0.7.tex; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24516569
- latent: nightfall_wyner_v0.7_release.tex; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24511398
- staged: NIGHTFALL_Paper_VI_v1.4.tex; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24522932
- causal: Causal_Observation_v1.tex; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24707248
- beyond: Beyond_Common_Information_Paper_V_v2.1_source_and_certificate.zip; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24521630
- asr: NIGHTFALL_ASR_v4.3_Source.zip; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24671292
- branch: Branch_to_Find_Magic_to_Hide_Complete.tex; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.25578564
- geometrybc: Geometry_Before_Coherence_v4.1.tex; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24706943
- globalprojection: Global_Self_Projection_Revised.tex; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24917114
- sld: NIGHTFALL_SLD_Sharpness_Proof_and_Checker.zip; source theorem/proof text, bibliographic citation user-provided source
- csp: CSP_v7.0_reproducibility.zip; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.24707136
- efsc: ../../priority-rebuild/efsc/manuscript.tex; source theorem/proof text, bibliographic citation https://doi.org/10.5281/zenodo.25438789
- realism: realism/Conditional_Realism/Conditional_Realism.tex; source theorem/proof text, bibliographic citation user-provided source

- tensor: supplied Nullity Projection for Tensor-Character Oracles v4.0 PDF, Theorems 1–3 and Corollary 4 transcribed with proofs and named splitting precedent, https://doi.org/10.5281/zenodo.24704392.
- EFSC: source proof section of the official manuscript; base arithmetic injectivity theorem is referenced.
- Conditional Realism: latest supplied Conditional_Realism.tex, internal clocks, coupled constraints, cylindrical sector and relative entropy reconstruction; source verification package retained separately.

All cited source results retain their stated hypotheses. The companion is a typeset synthesis, not a new proof replay. The supplied sources retain verification details.

## Classical-quantum geometric response, 25 Dec 2026
- Conditional Realism v3, Section 13: sharp affine-response obstruction, commuting noisy clocks and finite/Markovian timing tests. Complete supplied source: `verification/input-archives/Conditional_Realism_Source_3.zip`. All six numerical verification suites replayed: 110 checks passed. The stated 22 inherited Lean declarations are retained; this pass did not replay the Lean kernel.
- `gravity-discriminators.tex`: exact unequal-edge quantum correlation/PPT completion (two-norm region with explicit corner witness); full projected all-cut covariance closure, finite boundary lift characterization, covariance-aware three-clock determinant bound; independent-reading ray criterion. Written proofs and source-defined independent checks in `verification/new-gravity/check_gravity_completion.py` and `replay.log`. The complete new analytic results are not claimed to be Lean-proved.
- Closest related work includes Kafri–Taylor–Milburn (arXiv:1401.0946), Khosla–Altamirano (arXiv:1611.09919), Lami–Pedernales–Plenio (arXiv:2302.03075), and Feng–Vedral (arXiv:2611.12229, especially Appendix G). The last supplies symmetric diagonal-PPT/LOCC optimization; the new theorem directly gives the unequal-edge feasible region, not a global exclusive-priority assertion.
