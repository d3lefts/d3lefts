# External intake: Counting fast Collatz trajectories in an open interval (K = 4)

**Intake:** 2026-12-28. **Author:** Rahil Banthia. **Status:** source-pinned statement and proof-architecture review; independent finite arithmetic/orbit controls passed; full Lean build and external mechanical verdict not independently established here. No claim that Collatz is solved or that NIGHTFALL discovered this result.

## Sources and precise scope

- Public [Collatz density repository](https://github.com/anotb/collatz-density/tree/39759688d4c4f57379b428cb8ebfd3b9c6ab52e1), commit `39759688d4c4f57379b428cb8ebfd3b9c6ab52e1`; [paper](https://github.com/anotb/collatz-density/blob/39759688d4c4f57379b428cb8ebfd3b9c6ab52e1/k4/interval.tex), [finite example](https://github.com/anotb/collatz-density/blob/39759688d4c4f57379b428cb8ebfd3b9c6ab52e1/k4/paths.csv).
- Separate Lean proof [release/54604, immutable commit](https://github.com/anotb/collatz-density-local/tree/78408337962d97892a766d654872536fb8c7c976), `78408337962d97892a766d654872536fb8c7c976`. [Challenge](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/IntervalChallenge.lean), [solution](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/IntervalSolution.lean), [formalization record](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/formalization.yaml), [comparator policy](https://github.com/anotb/collatz-density-local/blob/78408337962d97892a766d654872536fb8c7c976/comparator.json).
- The public repository also presents separate descent-density and nontrivial-cycle-length assertions, with different source pins and assumptions. They are not part of this K=4 endpoint and were not verified in this intake. In particular, positive density is neither universal convergence nor even density one.

Let \(C(x)=x/2\) for even \(x\) and \(C(x)=3x+1\) for odd \(x\). Write \(\tau(x)\) for the first hit of 1 and \(\nu(x)\) for the count of odd inputs strictly before that hit. The finite count \(D(N)\) contains precisely odd positive \(x<N\) satisfying \(N<3x\), \(\tau(x)\le\lfloor10.42818\ln x\rfloor\), and \(\nu(x)\le\lfloor3.47606\ln x\rfloor\). The accelerated/Syracuse map \(U(x)=(3x+1)/2^{v_2(3x+1)}\) induces the same odd-departure count when stopped at first hit.

The endpoint declarations are:

```lean
theorem fast_count (N : ℕ) :
    (4 ≤ N → N ≤ 2^54604 * D N) ∧
    N / 2^54604 ≤ D N ∧ N / 2^65536 ≤ D N

theorem sharp_cutoff : D 3 = 0
```

Natural division gives rounded-down bounds for every natural N; the stronger unrounded inequality starts at N=4. The count is normalized by N, not by the number of odd starts in the interval. Compared with the prior [414806-exponent result](https://github.com/anotb/collatz-density-local/tree/11411b546e6fe269463730e0ff381ae435297b89), the coefficient gains \(2^{360202}\) with the same strict band and both clocks. Denominator \(2^{54604}\) has 16,438 decimal digits; the former denominator had 124,870. The published convention \(K=\min\{k\ge0:D_{\rm denom}\le2^{2^{2^k}}\}\) yields K=4 for this bound, since 256 < 54604 < 65536. K=3 would require exponent ≤256, not a mere rounding adjustment.

## Review of proof architecture

The paper builds backward from odd positive units with short remaining paths, using the last high value at threshold \(X=2^{14233}\) as a canonical anchor. Two distinct obstructions must be controlled:

1. **Exceptional residue coverage.** A five-stage common-lift paired-path estimate bounds the fraction \(f_m\) of bad unit residue classes via \(f_{n}\le q f_m^2\) with five Certified table values \(q=1.350728,1.557629,1.998978,2.713993,3.625490\). The ordered-pair counting argument retains shared-lift information: it is *not* a probabilistic independence assumption. Starting at \(0.732/2^{24}\) gives the final bound \(131/(100\,2^{762})<10^{-229}\).
2. **Weight concentration.** Small cardinality of bad classes alone does not bound their source mass. With \(Q=3^{8972}\), each individual class's weighted reciprocal source mass is capped by \(0.190476/Q\) (paper equation 13, with separate finite subdivision proof). The available scaled weight is ≥0.000342, the maximum lost weight ≤0.000325, hence a positive remainder ≥0.000017 (and reciprocal mass ≥\(2^{-771}\)). Independent arithmetic checks confirm the numerical implication, not the giant table's premises.
3. **Composition and clocks.** Backward prefixes, a suffix with 531 marks and 34,743 positions, and weighted interval visits are joined. The paper uses the same first-hit clocks after the join; exact finite certificates and inequalities constrain them. Further finite power and induction estimates cover smaller N.
4. **Overcounting.** The last high visit of a successful deterministic trajectory is uniquely fixed by its start. Once the shortcut cut length h is also fixed, the intermediate value and word are determined; the fixed suffix length identifies the remaining prefix. The candidate h values occupy an integer range of 15,258 positions, universally bounded by \(2^{14}\). This replaces an otherwise much larger multiplicity cost. Equation 8 allocates exponent 771 to retained mass, 19,797 to pair comparisons, 33,902 to suffix routing, 120 to weighted visits, 14 to duplicate starts; sum = 54,604. This is a compositional resource ledger, not a sum of empirically observed success probabilities.

The formal source chain was inspected: `D37Statement` defines the exact ordinary first-hit model, `D37Both` proves expansion/compression and simultaneous reachability equivalence, `D37Meaning` identifies the count and empty band, and `D37RidgeBridge` closes `density`, `all_cutoffs`, `k4` using `RidgeCount.full`, certified supply, comparisons, profiles and the header receiver. `IntervalSolution` imports the bridge and assembles the two endpoints without importing the challenge template. The challenge's two `sorry` placeholders are intentional comparison declarations, not a demonstrated hole in the solution.

## Provenance and checkability

| Source artifact | Git blob hash |
|---|---|
| Public `k4/interval.tex` | `e04414b56d4d4f3ca5edf29442c529f92d8005bb` |
| Public `k4/paths.csv` | `0def41aac07fa2c53e571639a6f44567b9c685a6` |
| Public `k4/check.py` | `dda3397e962f184a5c9ac003b36266aa36f7bb7d` |
| Lean `IntervalChallenge.lean` | `fa3722e50cdee6a1c372a6b41dc28269fdf7824e` |
| Lean `IntervalSolution.lean` | `7d3aa20b58466fec047e877e1f082727b57e9941` |
| Lean `D37RidgeBridge.lean` | `fc8db1842427f136d2361178ea02f3a368a80d9d` |
| Lean `lake-manifest.json` | `89a8bc63284f096d59cfdf8692c29dff468f8f04` |

Lean toolchain: 4.35.0-rc2; Mathlib pin `065356127b1dc0016f66b7283ce0ce2c4055aa55`; direct proof libraries Foundation `b14a241be34ab9e6a268d5033f3924760f447c22`, Pairs `324fc1d7c4b9c81da40908e73bdc0077183e664f`, Sources `719847ffd93bd207f18332e17a23322ec017222e`, Visits `8db39f483552452447c1ced26f0e5463b4777365`. Author reports zero sorry in solution dependency closure and standard axioms `propext`, `Classical.choice`, `Quot.sound`. The comparator permits those three only. [Push verification run](https://github.com/anotb/collatz-density-local/actions/runs/52328436027) was **in progress**, with profile job successful and verifier running comparator/provenance audit; no completed external verification receipt at intake time. The separate author-reported Lean success and ongoing CI are not an independent NIGHTFALL kernel replay.

Five checkouts need about 11.3 GB excluding history; 168 generated power files and 216 survival files need ~14 GB, plus compiled objects, Mathlib and temps. Largest generator consumes ~4 GB working memory. The build instructions specify little-endian machine, Python ≥3.11, C11/C++17 compiler, `lake exe cache get`, `lake build IntervalSolution`. Since this exceeds available workspace and other verification runs are underway, no full build was attempted. Author notes generated table digests are checked and Lean checks entry inequalities; a digest alone cannot establish the inequalities.

Credits: Banthia directed AI-assisted research; source credits Mazur's logarithmic-time density construction, Lau/Axiom Math refinement and formalization, Tao's Syracuse distribution, and Petridis/Mathlib Plünnecke–Ruzsa formalization. Papers CC BY 4.0; scripts Apache-2.0 and Lean packages individually licensed, per pinned README.

## Independent finite controls

The companion `independent_checks.py` uses integer and rational arithmetic only. It constructs rigorous log enclosures via the atanh series; both deadline floors agree at their enclosure endpoints. Ordinary and accelerated first-hit orbits are computed separately, without executing the upstream verifier. The optional table check requires the exact Git blob hash of the pinned CSV.

Results:
- 5,000 independent dual-clock comparisons for odd 1..9999: 2,614 successful starts across both limits. All 9,997 strict bands for N=4..10000 nonempty and satisfy the unrounded finite inequality. \(D(0..3)=[0,0,1,0]\), \(D(3072)=541\), \(D(10000)=1696\). Testing these small N validates edge cases and clock semantics, not the enormous asymptotic bound.
- Matched **all 541 source rows** for the N=3072 example, including odd-departure counts, exact ordinary step counts, last high value, and full odd orbit. 2,457 raw high visit occurrences above 1024, 834 distinct raw high vertices, 136 last-high anchors; restricting to one anchored occurrence per start removes 1,916 excess raw occurrences. Largest anchor fiber is 28 starts, so an anchor alone does not recover the start. Each successful path intersects the full set of canonical anchors exactly once.
- Exact digit length, K threshold and exponent total; five rational pair recurrences and class-mass reserve reproduced. These arithmetic checks do not establish the source's high-dimensional premise bounds.
- Negative control: odd orbit of 19 is 19→29→11→17→13→5→1. First descent below 16 is at 11, but 17 is the final high value, exposing why first drop is the wrong canonical cut.

## Concrete NIGHTFALL transfer: anchored dynamic certificate quotient

This is a portable finite lemma extracted from the manuscript's counting mechanism, not claimed as a novel Collatz theorem or a globally new theorem.

Let \(F:X\to X\) be deterministic, \(A\subset X\) the target, and \(H\subset X\setminus A\) a designated high or boundary set. For an input x whose first hitting time \(\tau_A(x)\) is finite and whose pre-hit path meets H, define

\[
 \lambda_H(x)=\max\{i<\tau_A(x):F^i(x)\in H\},\qquad a_H(x)=F^{\lambda_H(x)}(x).
\]

Define the last-boundary locus \(L_H\) as those successful \(a\in H\) whose future until first hit avoids H. Then every qualifying path hits \(L_H\) exactly once: its final high visit is in \(L_H\), and two distinct visits in \(L_H\) would contradict its defining future avoidance. The terminal portion is determined by the state, so this locus separates historical alternatives without assuming independence of reverse branches.

Suppose a family \(\mathcal C\) of successful certificates records an input x, the anchor, a cut at h steps before that anchor, and a canonical transition-labelled decomposition fixed by those data (as in Banthia, with a fixed suffix length). If admissible h lie in a finite set B, then the projection \(\pi:\mathcal C\to X\) has fibers of size at most \(|B|\): x fixes \(\lambda_H\), and h fixes the cut time, intermediate state and deterministic labelled segment. Hence
\[
 |\pi(\mathcal C)|\ge \left\lceil |\mathcal C|/|B|\right\rceil.
\]
Do not use this with free auxiliary labels or unrecorded nondeterminism: the decomposition must be canonical or the fiber bound multiplied by its remaining ambiguity. The converse (recovering x from the anchor alone) is false, as the 28-start fiber demonstrates.

Independent exhaustive finite check over **700 deterministic maps** with an absorbing target on 2–5 states, all **10,552 high-set cases**, **10,037 qualifying anchored first-hit paths**, and **15,813 cut certificates** reproduced the unique anchor, canonical cut injectivity and bounded multiplicity. This supports direct application in NIGHTFALL's evolving-system certification: when a transition record can recur or a state crosses a region boundary multiple times, use the final validated boundary event before a deterministic terminal condition, then charge only the admissible cut-length ambiguity. For finite histories/sealed records, this is a certificate compression and counting rule, not a new claim of dynamical recoverability without observations.

The related weighted obstruction law is equally operational. If a source distribution has total mass \(M\) over disjoint classes, at most \(e\) classes are excluded, and each class has mass at most \(u\), then retained mass ≥\(M-eu\). If only the count of bad classes is bounded but no per-class mass cap exists, one forbidden class may hold all the mass. Accordingly, NIGHTFALL's resource ledgers should track three separate things: semantic success class, retained mass after worst-case per-class obstruction, and certificate-to-input fiber cap. The manuscript's five pair reductions control the first exclusion count; its bounded last-visit slice controls concentration; its deterministic anchor limits overcount. These are composable quantitative certificates, rather than interchangeable evidence.

## Reproduce

```sh
python3 independent_checks.py
curl -fsSL https://raw.githubusercontent.com/anotb/collatz-density/39759688d4c4f57379b428cb8ebfd3b9c6ab52e1/k4/paths.csv -o paths.csv
python3 independent_checks.py --source-csv paths.csv
```

The table is fetched only when desired; it is not duplicated into the NIGHTFALL intake archive. `independent_checks.log` is the retained exact finite-check receipt. Full proof status remains separate.
