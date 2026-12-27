# Google DeepMind Formal Papers — December intake
**Intake:** 2026-12-06, user-provided link (archived user intake).
**Primary artifact:** [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886), commit 91adefe6461210c45db016e24d90cbff62062886, 2026-12-05; README blob aa5b06988894311b6b47d7883f7dc87b573e4101.

The repository uses shared PaperLib and separate paper repositories with pinned dependencies. Its formalization.yaml mechanism records axiom dependencies; megatheorems may be private Lean axioms, with transitive labels. The upstream README explicitly warns about AI-generated semantic errors, version mismatch and axiomatic assumptions. Absence of sorry cannot establish an unconditional result unless the complete dependency closure is audited.

The initial NIGHTFALL pilot is already recorded in [issue 1362](https://github.com/d3lefts/d3lefts/issues/1362). Candidate modules at this pin:
- PaperLib/Analysis/OperatorIdeal/GrothendieckConstant.lean
- PaperLib/Analysis/Matrix/SymmetricGrothendieck.lean

The prior pilot associates those modules with a GE v6 quadratic sign-output converse constant 1/18. This note adds provenance and scope but makes no fresh mathematical assertion about the converse. The candidate's semantic statement, transitive axioms, compatible toolchain and actual compiler replay should be checked before claiming certified reuse. The original pilot is not missing; this note makes the external intake independently discoverable.
