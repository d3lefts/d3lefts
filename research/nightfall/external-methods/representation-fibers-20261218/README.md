# Representation fibers, cost accounting and semantic preview — v1

2026-12-18 · NIGHTFALL external-methods intake, AI-assisted. [Source dossier](../../external-ingestions/2026-12-18_BADAPPLE_REPRESENTATION.md) · [flagship unification](../../FLAGSHIP_UNIFICATION_20261202.md) · [discovery graph](../../2026-11-task-distinction-engineering/DISCOVERY_GRAPH.json). Source credit Kevin Lin and the inspiration identified upstream.

## Research contract

Objective: classify when a visible or projected representation is sufficient for a target decision, and prevent apparent compression from being miscounted. Feasible scope: finite states, explicit deterministic observation and target functions, exact equality of observations. Best verified evidence in this intake: source-pinned static byte/code-point inventory and finite model calibration. No theorem about real Unicode renderers, tokenizers, agent capabilities or optimal audiovisual compression. Novelty requires an independently reviewed new resource separation, transferable sufficient condition or exact operational result beyond elementary fiber factorization; no prior-art clearance. Next test below is bounded to a fixed synthetic suite; stop if the same-input/same-action property is not meaningful or if the method falsely rejects ordinary legitimate text.

## Exact elementary abstraction

Let X be a finite set, O:X→Y an observation map and T:X→Z a target. The target is determined by O exactly when each O-fiber has constant T. Necessity follows because a function of O has the same value at equal observations. Sufficiency follows by defining the target on the nonempty fibers (arbitrary extension outside the image is not required). This is ordinary factorization, not novel mathematics.

On a synthetic product X=V×A^m with only the V-coordinate observed, each nonempty fiber contains |A|^m states. For a uniform hidden component independent of V, the exact conditional entropy is m log₂|A|. A fixed-length binary encoding that distinguishes the hidden component in a fiber must use at least ceil(m log₂|A|) bits. The observation can nevertheless be sufficient for any target depending only on V. Access to the hidden component and access to only its projection are different interfaces, not competing algorithms in the same model.

Representation cost must include stored bytes/bits, decoding assumptions and overhead; do not count one visual unit as one bit or assume renderer equivalence implies semantic equivalence. This extends the reading route of the existing observation and certification work without changing formal claims or resubmitting bounds.

## Internal exact calibration

Four visible classes, each containing 3^4=81 underlying states, give 324 states. All 52,326 unordered distinct pairs are checked: 12,960 agree on visible observation; 8,748 of those differ on the first hidden coordinate; none differ on visible parity. Thus the two target tasks have different sufficiency despite identical observation cost. The verifier processes only synthetic tuples, not Unicode payloads.

Replay: `node research/nightfall/external-methods/representation-fibers-20261218/check_fibers.cjs`.

Observed Node v24.24.0 exit 0; script SHA-256 `08a6a288339608c79adb11084adc159f45c37c9b3661f43daec82f63c0a5a8b1`. See [receipt](receipt.json). This is an author-side exact finite calibration and an elementary derivation, not independent review or Lean certification.

## Transfer operators and next test

Problem → representation → mechanism → operator → construction → certificate → limit → transfer:
apparently compact information → explicit raw/projected pair → observation fibers → fiber invariance test → task-specific sufficiency or collision witness → exact pair audit → fixed model and no free decoder → trustworthy evidence interfaces and priced representation transformations.

For an authority boundary, separately compare projected preview, structured intended action and actual effect-bound argument identity. Pre-register a finite suite of benign, inert inputs with distinct underlying serialization, including legitimate variation selectors, ordinary multilingual text and malformed inputs. Test whether ambiguities are surfaced and whether same-preview/different-action pairs are rejected. Preserve original bytes for provenance; never execute arbitrary decoded text, silently strip legitimate Unicode, or claim that normalization alone authenticates a decision. Prediction: exact action binding rejects mismatched inputs that visual-only approval misses. Alternative: over-restrictive policy harms legitimate uses without adding relevant protection. Measure false rejection and missed mismatch rates against an independently designed checker. No claims about a deployed agent or a generalized security guarantee until tested and reviewed.
