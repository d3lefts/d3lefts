# A Common Geometry — research checkpoint

Owner-frozen V1.1, December 6, 2026 (America/Chicago). Research archive only; not a release or publication-catalogue update. The manuscript PDF will follow the existing publication workflow. Frozen PDF SHA-256: `d75a0e51052f60b50d208f5bd54e16edaf8387d953085069fc6688cbda4f2650`.

## Findings and scope

- Charged spin-Dirac geometry: calibrated local/global reconstruction, charge contrast isolating Maxwell energy in the fourth heat coefficient, stable coefficient extraction and relative spectral identifiability.
- Fixed-volume S² × S² Einstein–Maxwell test: equal volume and flux do not fix Λ; charge-contrast gap 3/4; original branch-order reversal at Weyl-squared coefficient 1/96; distinguish action ordering from the corrected continuous minimizer. Curvature-squared terms are not removed by fixing volume.
- Section 7: local nonsingular divergence-preserving boundary insertions; weighted Ward telescoping at arbitrary loop order in the specified planar, single-boundary 1PI sector; singular power-counting upper-bound maximizer closure with nonsingular external labels. Theorem 33 and Remark 38 of Hekkelman, van Nuland and Reimann, *Power Counting in the Spectral Action Matrix Model*, are the direct comparison. Signed/unsigned graph conventions are reconciled in the manuscript.
- Historical handoff: 6,677 graph transformations and 686 algebraic checks reported; separate earlier checkpoints include a reducible-diagram obstruction and 125 local checks (61 singular). These are not fresh replay evidence.
- Reproduced author-side controls: 1,343 exact weighted controls and 62,860 singular-stratum controls (52,246 with nonempty singular face sets). These finite checks do not independently establish graph coverage or amplitude sharpness.

## Replay and review

Run `sha256sum -c SHA256SUMS.txt`, `python3 common_geometry_weighted_check.py`, and `python3 common_geometry_singular_check.py`. See REVIEWER_GUIDE.md and manuscript for precise assumptions, bibliographic comparisons and limitations. Archived logs are from the frozen review packet. The original review packet also includes the PDF, whose digest is recorded above.

Status: author-side derivations, not independently reviewed or Lean-certified. Targeted prior-art assessment, not comprehensive priority clearance. Remaining targets: actual amplitude-growth sharpness versus upper-bound maximizers, unrestricted graph classification, singular/nonsingular maximizer inclusion, and mixed external labels. No claim of a complete solution to both conjectures in Remark 38 or of a physical Lorentzian unified theory. Freeze V1.1 pending independent review; preserve superseded checkpoints in conversation history.

Transfer mechanism: filtration-preserving graph operations and signed weighted telescoping; invariant singular-stratum counts permit projection to bound maximizers within the proven sector. Next decisive experiment after review: derive matching lower bounds or identify systematic cancellations on an explicitly specified spectral family.
