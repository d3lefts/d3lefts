# Changes in v2.2 against v2.1 (2026-12-10, second and third review rounds)

Each point was checked before it was applied. A preview of the second-round PDF circulated with the v2.1 label; v2.2 is the first labelled release of these changes.

- **Theorem 10.5(d), proof.** The rotation must be by −arg w, i.e. ζ ↦ ζ·w̄/|w| on V∖H: with ζ_θ = ζe^{iθ1_{V∖H}}, α picks up e^{−iθ}, so θ = −arg w makes every b real. The statement is unchanged.
- **Theorem 6.5, proof.** L₀ = 2C√N is not rational in general although the theorem promises a rational L₀; now L₀ = 2C⌈√N⌉.
- **Abstract.** The T-count 9 is again qualified as "among diagonal third-level memories" (the qualifier was lost in the v2 rewrite), matching Theorem I and Remark 13.5. Still 250 words.
- **Version labels.** Date line "December 2026 (v2.2)"; bundle `branch-magic-v2.2-certificates.zip`.

- **Lemma 3.3(iii)** was false as stated: an exact protocol may start with a redundant (e.g. constant) reading, and then the inequality reads A ≥ 1 + A. Now stated for the protocol's own length m (m ≥ 1 + sup A(fibre)), and for A(X) only when the protocol is shortest. Theorems 5.1 and 5.6 now apply it to a protocol of length at most a; their conclusions are unchanged.
- **Proposition 19.1.** The proof did not establish the lower bound h_D(C^[1]) ≥ h_B: the block-projection argument fails whenever the light words of F already generate B (the Steane pair is such a case: B needs weight 4, F is generated in weight 3). The proposition now states d_eff·h_D(C) ≤ h_D(C^[1]) ≤ max(h_B, d_eff·h_D(C)), proves both bounds in full (including lo·lo = 1 and the description of the checks), and keeps equality when d_eff·h_D(C) ≥ h_B, which covers the Steane case h_D(C^[L]) = 4·3^L used later. A random search over 388 CSS pairs and outer codes found no counterexample to the unproved general lower bound; the paper says it is open and unused.
- **Theorem 18.2.** The Steane formula now carries "whenever K(ρ) ≥ 2"; b_L = w_max·d_eff^(L−1) is stated for L ≥ 1 with b_0 = 0 (J_0 is the identity); the proof inducts on L from L = 1. Theorem 19.2's proof now notes every memory on C_22 has K ≥ 9, replacing a parenthetical that used b_L at L = 0.
- **Certificate bundle.** `make_bundle.py` builds `branch-magic-v2.1-certificates.zip` (scripts, logs, manuscript, manifest) reproducibly; Appendix A names it. The DOI placeholder stays until the archive is deposited.
- The manuscript is now 33 pages.

# Changes in v2.1 against v2 (2026-12-10, after external review)

Triaged from a ChatGPT referee report; each point was checked before it was applied.

- **Theorem G (introduction).** v2 said index-two determination fails exactly when the phase solves the four-point system. That needs the hypotheses of Theorem 10.5(c) and Lemma 11.2 (cross-intersection, forced rank-one kernels covering every visible character). Counterexample, recomputed: C = F_2^2 ⊕ Rep_3 at k = 3 has h_D = 2, cr D = 3, C_3 of index two, a single cross shift whose window kernel is two-dimensional, no forced kernels, and the constant memory has b = i/2 and 1/2, so it is determined. Theorem G now states the disc criterion in general and the four-point reduction under those hypotheses. Sections 10–11 already carried the hypotheses; unchanged.
- **Open problem 20.3(1).** The "equivalent" question omitted the case emb = 2k. Since C ≤ 2k+1 and A ∈ {k, k+1}, a counterexample needs A = k ≥ 2 and emb ∈ {2k, 2k+1}; restated.
- **Appendix A.** The directory link 404s until this branch is merged; the appendix now also gives the immutable commit link (bcf310e, where the scripts are byte-identical to this version). The DOI placeholder stays until the archive exists.
- **Remark 18.3** now cites Yu–Shi–Chiribella–Zhao, arXiv:2604.05508 (power-law robustness of unique determination; exponent ≥ 1/2 for stabilizer states). New reference [51].
- Date line reads "December 2026 (v2.1)".

Not adopted: the report's numerical scores and its claim of an independent checker (not reproducible from the report; its stated results agree with `verify_all.py`).

# Changes in v2 against the original PDF (SHA-256 d19e0d18…944)

Numbering below is the original's; v2 keeps every theorem number, table number and page count (32).

## Mathematical correction

- **Proposition 6.6.** As stated, the bound δ/M fails for large δ (no error can exceed the size of the segment) and when M = 0. Replaced by: if K contains a segment of length 2ρ₀ > 0 and the repertoire has Euclidean operator norms at most M > 0, every deterministic adaptive protocol with per-reading errors at most δ has worst-case error at least min{δ/M, ρ₀}, hence at least δ/M for δ ≤ Mρ₀; the proof also covers M-Lipschitz readouts. This is the corrected statement recorded on `cert/branch-magic-20261210` (commit e68a380, `research/nightfall/2026-12-10-branch-magic/CORRECTION.md`), with the segment length renamed to avoid a clash with L and L₀. Dependent text: Theorem B now says the linear order is sharp "for small δ". Theorem 6.5 and the asymptotic sharpness claim are unchanged.

## Corrected statements of fact about the verification

- **Theorem 13.4, proof of the lower bound.** "finds no admissible O" now states what the enumeration finds: exactly six sets satisfy condition (i) for every pair, all of size 8, each with Σ m_j = 8 even, so none is admissible. (Recomputed independently by `t_count_check.py`.)
- **Appendix A, item (iii).** "matched … and none matches" was false: six sets have zero syndrome and are excluded only by the mod-4 total-incidence condition. Rewritten accordingly.
- **Appendix A.** The original named three scripts, two of which (`sync_check.py`, `t_count_check.py`) existed nowhere in the repository, and said Theorems 12.1/12.3, Example 7.3, Lemma 18.1, Table 5 and Section 15 were not covered, although the 2026-12-09 checker covers them. Rewritten: repository location and DOI placeholder, entry point, all nine scripts with their scope, the numpy/sympy dependency of the sweep replay, and an explicit list of what is not rechecked.
- **Table 2 caption** now lists exactly which rows the scripts recheck. **Section 15** no longer says the sweep is unchecked (it is replayed exactly); the pair-system trials remain unchecked.

## Abstract

Rewritten from 378 to 249 words (each formula counted as one word) without symbols that are defined only later (emb, Čech cohomology notation, h_D, Q_Cl, d_eff). Same results, same order; the detailed list of index-two certificates, the coset-label remark and the Steane 3^L figures are left to Theorems G, J and M.

## Wording and notation

- Theorem 5.1: "one reading chosen from them" → "one reading chosen according to their values" (the final reading is not one of the k fixed ones).
- Proposition 4.6(c): UW_k(K_k) = 0 → UW_{2k}(K_k) = 0, the width at the order being compared; the proof notes dim K_k ≤ 2k so (b) applies.
- Theorem 12.1 and Proposition 16.3: the undefined B_q and B_{x₁x_{m+1}} are replaced by the polarizations written out.
- cr(D) → cr D throughout (Theorem J, Lemma 8.4); ϵ → ε throughout (Theorem 6.4, Remark 18.3).
- Theorem 16.1 rephrased so the statement fits the line.
- §1.6: the stray raised mark after "verification scripts" is now a period.

## Citations

- [46]–[48] (author's Zenodo preprints): each DOI was resolved and the record checked (title, author); version and date added: [46] v1, 25 Nov 2026; [47] v1, 25 Nov 2026; [48] v1, 1 Dec 2026. DOIs and arXiv identifiers are now links.
- [26], [27], [42] were checked against arXiv and are cited correctly; unchanged.

## Not changed

All other statements, proofs, tables, the acknowledgments and the reference list order.
