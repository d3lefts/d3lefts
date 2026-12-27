# Math 2.0, Math 3.0 and Physics 3.0 — comparative research intake

**NIGHTFALL Research | 27 December 2026 UTC**

## Evidence policy

The projects by Duc-Tam Nguyen are useful educational/reference ecosystems, not a blanket proof authority. This intake pins their actual source/export versions, counts formal declarations separately from prose coverage, and checks two mathematical identities independently. No external content is reproduced in this package, no Lean kernel was run, and no GitHub changes were made. The source inventories are static evidence, not a semantic fidelity review of every prose-to-Lean statement.

## 1. Math 3.0 handbook and formalization

- [Handbook](https://github.com/tamnd/math3-handbook/tree/2f870a620ba8c36a9c0024f009c4f63ac1b25f92), default branch snapshot `2f870a620ba8c36a9c0024f009c4f63ac1b25f92` (commit time 2026-12-27 11:20:21 +07:00). The [edition file](https://github.com/tamnd/math3-handbook/blob/2f870a620ba8c36a9c0024f009c4f63ac1b25f92/EDITION) pins [math3-lean](https://github.com/tamnd/math3-lean/tree/8907d77219d601b48ccf7c73dca3897daea807e3) `8907d77219d601b48ccf7c73dca3897daea807e3`, tag v0.2.33, Mathlib and Lean 4.36.0, and agent v0.2.50. The [Lean release](https://github.com/tamnd/math3-lean/releases/tag/v0.2.33) publishes a `book.json` asset whose recorded SHA-256 matches the 9,784,345-byte handbook export exactly: `002e7089d787cd23489dcee8da592fca891d6ba28389809f0147552b23e624ca`.
- The handbook plans 302 volumes. Its contents, formal source, build tools, and website are separately versioned repositories. The prose is CC BY-NC-SA 4.0; its figure/example code MIT, the Lean source Apache-2.0. These distinctions matter if adapting material; this note uses original prose and direct links.

### Observed formal coverage

| Measure | Count |
|---|---:|
| Exported tagged declarations | 10,533 |
| Reported proved (4,759 theorems + 582 solutions) | 5,341 |
| Reported defined | 2,618 |
| Reported stated (1,992 Prop-valued statements + 582 exercises) | 2,574 |
| Export flags incomplete or sorry-dependent | 0 |
| Canonical English Markdown files scanned | 15,145 |
| Unique theorem/proposition/lemma/corollary directive labels | 15,710 |
| Labels with a matching proved export in same volume | 4,381 (27.89%) |
| Labels with explicit `::: lean` tie directive in same volume | 4,367 |
| Volumes with these prose directives / with a proved match | 106 / 57 |

The denominator counts explicit canonical-English theorem-like directive labels, not informal identities buried in prose or translation copies. It does not automatically decide which statements are in the author's intended formalization backlog, and multiple declarations can share a label. Nevertheless, the broad README claim of a Lean proof for each theorem is **not supported as a statement of current whole-corpus coverage**. The pilot volumes A1 (173/173), F1 (133/133), N1 (227/227) have complete label coverage in this scan; e.g. A2 109/201, N2 104/157, D1 190/213, P1 155/161, C1 49/132, T1 71/153, A10 40/241. Coverage is highly uneven. `audit.json` includes the full per-volume count and samples of unmatched labels.

### What was actually checked

The pinned formal source has 1,561 `.lean` files in the scanned libraries. Every export references an existing file (1,469 distinct files). Five generated algorithm auxiliary definitions have `[0,0]` source ranges; all remaining entries have valid ranges and matching nearby `@[book "..."]` text. This is a label/path/range check, not parsed Lean syntax or proof validation. A lightweight nested-comment/string-masked lexer identifies 587 `sorry` tokens in exercise files and no listed escape-hatch tokens in library/solution files. The project explicitly allows exercise stubs in its CI; this is consistent with a completed solution being separately reported in the export. The export reports only `propext`, `Classical.choice` and `Quot.sound` dependencies; no independent kernel reconstruction of that report was attempted.

The [pinned CI script](https://github.com/tamnd/math3-lean/blob/8907d77219d601b48ccf7c73dca3897daea807e3/scripts/ci.sh) uses mathlib cache, dependency/import checks, builds, tests, axioms checks and export generation. GitHub Actions API returned zero exact-head runs for both pinned Math3 repositories at intake time; this is absence of an observable exact-head Actions receipt, not evidence of a failed build. There is an exact matching release-asset digest, strong provenance but not independent replay.

## 2. Math 2.0: knowledge graph, not a formal theorem count

[Live site](https://math2.tamnd.com/) / [JSON index](https://math2.tamnd.com/api/nodes.json) identify a development build of [tamnd/math2](https://github.com/tamnd/math2/tree/35d5da104f2b90e930cd762570f4d67e50027674) at commit `35d5da104f2b90e930cd762570f4d67e50027674`, built 2026-12-27T03:43:45Z in the JSON retrieved. The independently downloaded home footer names the same commit. Index version `dev`, schema `node.v1`. Prose CC BY-SA 4.0, metadata CC0, code Apache-2.0.

The index contains 29,391 unique tags (no duplicates), including 4,951 statement nodes, 1,584 proof nodes, 9,260 concepts, 7,321 definitions and 1 computation. A proof node is not necessarily a kernel-checked proof. The [frontier](https://math2.tamnd.com/explore/frontier/) reports 3,418 statements lacking a linked graph proof and no build data giving evidence levels. The [reviewers page](https://math2.tamnd.com/reviewers/) reports no completed human fidelity reviews. Do not divide the number of proof nodes by statements and call the result formal coverage (proof-to-statement linking is not bijective). The [inventory](https://math2.tamnd.com/api/inventory.json) reports 254,915 rows, 351,478 mentions, and 97,443 open rows, distinct from published node count. The kinds and layers sum exactly to the row count, and source mentions reconcile. The outcome counts sum to 254,969, 54 above the reported rows (equal to the merged count); this could reflect overlapping accounting or a summary inconsistency, and should not be silently treated as a partition. Math2 is best used for discovery, prerequisites and source navigation; a theorem must still be checked in the source and, when claimed, its exact formal binding.

## 3. Physics 3.0: physical-model assumptions and deployed vs source revisions

[Physics3 site](https://physics3.tamnd.com/) has build metadata `20261221T041538Z-82cd5236ad86`; [deployed volume manifest](https://physics3.tamnd.com/read/volumes.json) pins the handbook [release commit 82cd5236ad86ed7481fc39c54a608487a4aa1e64](https://github.com/tamnd/physics3-handbook/tree/82cd5236ad86ed7481fc39c54a608487a4aa1e64), v0.1.6, 21 December 2026. Site shell repository [tamnd/physics3](https://github.com/tamnd/physics3) HEAD at intake `c8f8d4746f3b0632f78b606bb855962e4349655f`; this is not asserted to be the deployed shell commit. The current handbook source HEAD [9faa35d29d1b74f3bb5bbdfc82ed4170a492c749](https://github.com/tamnd/physics3-handbook/tree/9faa35d29d1b74f3bb5bbdfc82ed4170a492c749) is newer. Formal-repository current HEAD `35ef52b5f78fbe4c04b7457f6e96500eca606d33` is not the edition pin.

| Export scope | Deployed site handbook | Current handbook HEAD |
|---|---:|---:|
| Pinned formal commit | `38a9eb379de4a01bb644a4352b6603aa2ad08c54` | `94a54fcfaa616a868a3a137addec8a23ad114ebf` |
| Formal release tag | v0.0.9 | v0.0.14 |
| Tagged declarations | 82 | 128 |
| Proved theorem declarations | 73 | 119 |
| Other declarations | 9 | 9 |
| Reported incomplete/sorry flags | 0 | 0 |
| Actual formal `.lean` files scanned | 26 | 32 |
| Source files referenced in export | 21 | 27 |
| Exact pinned GitHub CI receipt | [success 50684273961](https://github.com/tamnd/physics3-lean/actions/runs/50684273961) | [success 50817444296](https://github.com/tamnd/physics3-lean/actions/runs/50817444296) |

Both exports match exact release asset digests, use Lean and Mathlib 4.36.0, and pin Physlib `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2`. All exported label source ranges passed the same static test; neither pinned source scan found listed escape-hatch tokens in its scope. The home page displays Mechanics 13/13, Oscillations and Waves 12/12, E&M 12/13, Mathematical Methods I 1/14, Astronomy 0/13 chapters, with 181 books planned. Existing formal declarations cover M1, M2, E1 only. The large handbook archive transfer timed out, so no independent entire-prose-law denominator is claimed; the table measures exported proof coverage, not all displayed physical laws. The exact source proof objects and official CI receipt are stronger evidence than a marketing claim, but are not an independent rerun. Physics3's phrasing appropriately restricts formal ambitions to laws and derivations expressible in Lean. Physics assumptions still require physical justification, separate from formal derivation.

## 4. Exact mathematical transfer: three values do not require three connectives

Math2's [Sheffer function concept](https://math2.tamnd.com/wiki/sheffer-function/) has tag `1K829SJG3K` in the pinned index. Its published homepage example supplies the binary operation \(w(x,y)=(\max(x,y)+1)\bmod3\) on \(D=\{0,1,2\}\). We independently generate its unary clone from the variable alone, using the pointwise rule \(u,v\mapsto w(u,v)\). Exact closure counts are 1,2,4,8,17,26,27,27. There are precisely \(3^3=27\) functions \(D\to D\), so this is a finite exhaustion proof of unary completeness. It establishes all constant unary maps and order reversal \(r(x)=2-x\) as terms. Let \(s(x)=w(x,x)\). Then \(\max(x,y)=s(s(w(x,y)))\), and \(\min(x,y)=r(\max(r(x),r(y)))\).

For any desired finitary function \(F:D^k\to D\), and a cell \(a\in D^k\), take the unary selector \(d_{a_i,F(a)}(x_i)\) equal to \(F(a)\) if \(x_i=a_i\), zero otherwise. Each selector is present in the verified unary closure. The minimum of the k selectors equals \(F(a)\) at precisely the required cell (or identically zero when \(F(a)=0\)). The maximum over cells realizes \(F\) exactly. Hence a single binary operation and free variables generate every positive-arity finite ternary truth function; nullary constants can be viewed separately, or represented by dummy-variable constant terms. The accompanying checker additionally verifies every one of the \(3^9=19,683\) binary truth tables, totaling 177,147 entries.

**Relevance and boundary:** this illustrates why an unconstrained claim that three primitive operations are universally minimal cannot follow from a ternary alphabet. Functional completeness is compatible with one binary primitive when composite encodings are unrestricted. This does not contradict a distinct three-generator theorem on a specified typed or resource-accounted observation language: it says the types, locality constraints, allowed parameterization, and cost model must be explicit. The finite model does not reproduce continuous readouts, arbitrary quantum instruments, observational dynamics or physical realizability. The constructive proof is an independent verification of an existing example, not a global priority claim.

## 5. Exact physical transfer: invariant determination versus full trajectory

The deployed [Physics3 M1 Lean orbital source](https://github.com/tamnd/physics3-lean/blob/38a9eb379de4a01bb644a4352b6603aa2ad08c54/Physics3/M1/Ch12Orbits.lean), lines 54–104 and 259–281, fixes planar Kepler dynamics with positive gravitational parameter \(\mu\), noncollision and differentiability, and Newton's inverse-square acceleration. The exported `KeplerMotion.eccentricity_energy` and `energy_radial` provide an excellent small, nonrelativistic example of determination under evolution.

Write \(r^2=x^2+y^2\), \(h=xv_y-yv_x\), \(E=(v_x^2+v_y^2)/2-\mu/r\), and \(\mathbf e=(v_yh/\mu-x/r,-v_xh/\mu-y/r)\). Expansion gives

\[
|\mathbf e|^2=1+2Eh^2/\mu^2,
\qquad E=\frac{(xv_x+yv_y)^2}{2r^2}+\frac{h^2}{2r^2}-\frac\mu r.
\]

The independent checker proves both polynomial/rational identities symbolically. For \(\mu=r=1\), consider snapshots \((x,y,v_x,v_y)=(1,0,0,1/2)\) and \((0,1,-1/2,0)\). They have the same record \((E,h)=(-7/8,1/2)\) but distinct eccentricity vectors \((-3/4,0)\) and \((0,-3/4)\). These are rotation-related bound-orbit initial data with nonzero angular momentum. Thus the record determines the eccentricity magnitude \(3/4\) but not its oriented vector, position or phase. It is an exact collision illustrating NIGHTFALL's target-through-record criterion: a conserved pair need not be a complete dynamical state. Conic classification by energy requires the nonradial hypothesis \(h\ne0\); the algebraic identity itself remains valid when \(h=0\), where magnitude is 1 irrespective of energy. This is Newtonian mechanics under the model assumptions, not an Einstein-gravity or quantum derivation.

## Replay and recommendations

`ternary_check.py` (Python standard library) and `kepler_check.py` (SymPy 1.14.0) run independently with no external source or network. `audit.py` is a reproducible static crosswalk after placing pinned copies in the named folders and obtaining `book.json` exports. It does not need Lean. `audit.json` is the resulting static evidence; `receipt.json` pins the source hashes, CI identifiers and checker results.

For NIGHTFALL's forthcoming archival infrastructure, adopt stable typed theorem IDs, an immutable edition manifest linking the mathematical prose, Lean declaration source and checker/package, machine-generated status flags, and independently recorded semantic fidelity and replay status. Keep planned/written/tied/kernel-checked/independently replayed distinctly visible. Use the Math2 graph to find precursors, Math3 to locate and reuse formal statements only after verifying scope, Physics3 as a library of classical benchmark models with explicit dynamics hypotheses. The three resources together are promising organizational precedent; they do not subsume the flagship's novel inverse tests or establish a physical grand unification.
