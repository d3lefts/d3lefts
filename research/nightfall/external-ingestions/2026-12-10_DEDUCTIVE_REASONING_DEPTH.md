# Deductive reasoning depth — external ingestion, 2026-12-10
Version 1.0. External research / scoped author-side transfer; no new novelty, peer-review or Lean certification claim.

## Primary source and custody
Nil Fajas Descamps, Cédric Koller, Dario Sergo, O. Duranthon, Lenka Zdeborová, *Phase transitions in depth of deductive reasoning: The Sudoku problem on random graphs*, arXiv:2612.12049v1 (submitted 7 December 2026).
- Versioned source: https://arxiv.org/abs/2612.12049v1 ; full HTML: https://arxiv.org/html/2612.12049v1 ; DOI: https://doi.org/10.48550/arXiv.2612.12049
- Code and data: https://github.com/SPOC-group/Phase-transitions-in-deductive-reasoning-the-Sudoku-problem-on-random-graphs/tree/929046bf7b2295fa752acc1dd9d999bd91e3fa9b (main commit verified 2026-12-10). Repository lists finite_H_shooting.py, infinite_H.py and data/. No upstream computation replay or PDF byte custody; HTML sections I–VI, relevant Appendix A, and Table 1 inspected. Article HTML declares CC BY 4.0; no source code or data copied.
- Credit all five authors. This is a preprint, not an independently established theorem about LLMs.

## Extracted mechanism and evidence boundary
On a properly q-colored d-regular graph, start with revealed vertices S. Synchronous direct deduction (DD) adds a vertex if all other q-1 colors already appear among its known neighbors. The depth T is the first round at which all vertices are known; seriality is mean(t_v/T), defined as zero at T=0. Defining sets (unique completion) and strong defining sets (DD completion) are different concepts.
Sections II–III distinguish fast, marginal and mixed regimes. Fast branch has an exponentially decaying unresolved fraction and a heuristic logarithmic finite-size depth; the slow branches traverse marginal fixed points, with an additional terminal burst in the mixed branch. Empirical depth near greedy minimum is compatible with N^(3/4) in tested cases, not a proved exponent. Table 1 reports replica-symmetric critical densities 0.4638 for (q,d)=(4,5) and 0.2705 for (4,7), respectively continuous and discontinuous seriality transitions. Replica symmetry, self-averaging, finite-horizon limits and ensemble differences constrain inference; 1RSB analysis does not prove exactness. Greedy-designed instances are not established to be thermodynamically typical.
Section IV reports lower-depth engineered hint sets even below the typical critical density. Random addition appears logarithmic; Min-T addition appears bounded in tested sizes. Static warning-propagation fixed points need not be reachable from the hints (§III); preserve temporal closure rather than treating static consistency as a certificate. No general random-graph threshold theorem or model-level speedup inferred.

## NIGHTFALL transfer: closure depth is a separate resource
Read [flagship unification](../FLAGSHIP_UNIFICATION_20261202.md), [latest research reconciliation](../LATEST_FINDINGS_20261209.md), and [team roles](../TEAM_ROLES_20261029.md). Connect to Generation and Extraction (resource-relative generation/extraction and task-relative cost), Branch to Find, Magic to Hide (instruction/representation costs), and the task-distinction discovery graph at ../2026-11-task-distinction-engineering/DISCOVERY_GRAPH.json. This note is a linked extension, not an edit to the historical graph or a change to any manuscript's evidence status.
Problem → Representation → Mechanism → Operator → Construction → Certificate → Limitation → Transfer:
finite reasoning budgets → directed premise hypergraph / monotone closure → inaccessible or slow dependency chains → certified intermediate-lemma placement → exact horizon-constrained seed selection → earliest-round replay and blocker witnesses → fixed rule system and certified inputs only → proof-library retrieval and Lean dependency scheduling.

For a fixed proper coloring x, define C_0=S and C_(r+1)=C_r union {v: for each a != x_v some neighbor of v in C_r has color a}. The exact recurrence for non-hints is
t_v = 1 + max_(a != x_v) min_{u adjacent v, x_u=a} t_u,
with min(empty)=infinity; hint times zero, q>=2. Forward iteration determines the times. To certify a finite proposed labeling, check every hint time is zero, every non-hint time positive, and the displayed equalities. Induction on rounds proves that the set of times <=r is exactly C_r, including infinite labels if permitted. The checker also verifies proper coloring, so DD deductions are sound. This is a finite reformulation of the source rule, not a novelty claim.

Exact obstruction dual: write U_r=V minus C_r. Then U_(r+1)={v in U_r: exists a != x_v with every neighbor of color a in U_r}. Nonempty U_H certifies failure of the horizon-H budget; a nonempty stable residual certifies failure of DD, not nonuniqueness. Generalize to finite monotone Horn rules: a vertex survives if every rule deriving it has at least one surviving premise (empty-premise rule never blocked). A valid derivation certificate is a separate object from the computation of an intermediate fact; any use of cached theorem results must check dependency and assumption compatibility.

Define b_H(S)=min{|A|: A subset V minus S, C_H(S union A)=V}. Monotone in H and S; optimize weighted verified lemma acquisition in a specified finite rule system, not total model reasoning, token length, query count or semantic entailment. Candidate benchmark: choose equal cost hints by random, earliest-DD, critical-depth and exact bounded-horizon optimization; compare final depth, work, verification cost and reuse across tasks. Prediction: targeted hints outperform random/earliest on deep instances; alternate: gain vanishes under equal certificate-acquisition cost. Use identical graph, coloring, seed budget and verifier; no free oracle for unknown correct hints.

## Exact elementary calibration (author-side, not original mathematics)
For even cycle C_(2m), m>=2, proper alternating 2-coloring and any nonempty S, DD equals radius-r graph-neighborhood expansion. Thus t_v=distance(v,S). With m hints, alternating hints give T=1, contiguous hints leave a gap of m hidden vertices giving T=ceil(m/2). The latter is maximal because no gap can contain more than m hidden vertices. Same graph, coloring, hint density 1/2 and unique solution; depth separation grows linearly. This is a deterministic q=d=2 example, not a contradiction of the paper's typical-ensemble results.
Internal finite check on 2026-12-10: all half-size hint sets of even cycles of sizes 4,6,8,10,12,14,16, 17,574 sets in total, compared synchronous bitset expansion to separate nearest-hint distance computation. Min depths all 1; maxima 1,2,2,3,3,4,4. No mismatches. These are two algorithmic paths in one session, not independent reviewer certification. Standalone reproduction (Node.js, equivalent to the executed JS loops):

```js
let count = 0;
for (let n=4; n<=16; n+=2) {
  let lo=Infinity, hi=0, full=(1<<n)-1;
  for (let s=1; s<=full; s++) {
    if (s.toString(2).replace(/0/g,"").length!==n/2) continue;
    let a=s,t=0;
    while(a!==full) {
      a=a|(((a<<1)|(a>>(n-1)))&full)|(a>>1)|((a&1)<<(n-1));
      t++;
    }
    let dist=0;
    for(let v=0;v<n;v++) {
      let z=n;
      for(let h=0;h<n;h++) if(s&(1<<h)) {
        let d=Math.abs(v-h); z=Math.min(z,d,n-d);
      }
      dist=Math.max(dist,z);
    }
    if(t!==dist) throw Error("mismatch");
    lo=Math.min(lo,t); hi=Math.max(hi,t); count++;
  }
  if(lo!==1 || hi!==Math.ceil(n/4)) throw Error("extrema");
  console.log(n,lo,hi);
}
if(count!==17574) throw Error("count");
```

## Next decisive experiment and stop rule
Objective: assess whether certified intermediate-result placement reduces critical path at fixed acquisition/verification cost in an existing proof DAG or Horn system. Baseline: source Min-T and exact cycle separation above; closest checked external reference is this paper, especially §§II–IV and references to strong defining sets, finite-time threshold activation and deductive hypergraphs. No broader prior-art clearance. Remaining gap: scalable exact or bounded approximation for horizon-constrained placement with alternative rules and heterogeneous costs; no guaranteed transfer to Lean wall-clock performance. Pre-register fixed DAG/rule set and candidate budget, count replay rounds and total proof checking work, compare exhaustive optimum on <=20 candidates against greedy and random, with separate direct closure verifier and adversarial cycle/alternative-premise cases. Budget: one small exact suite before any large search. Stop if target depth is unchanged or proof-acquisition cost outweighs gains; do not claim a general speedup without independent replication. Non-author review, priority check, and formal verification required before promoting any proposed new theorem. No compiler workflow or manuscript changes authorized by this ingestion.
