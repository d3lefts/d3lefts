# Sébastien Krier — Intelligence as a Resource
External intake · 2026-12-26 · conceptual and institutional AI-safety research, not a NIGHTFALL theorem

## Primary source and claims

Sébastien Krier, *Intelligence as a Resource: How exactly should we think about artificial intelligence?*, [arXiv:2612.04545v2](https://arxiv.org/abs/2612.04545v2), [33-page PDF](https://arxiv.org/pdf/2612.04545v2). ArXiv records v1 on Dec 2 and v2 on Dec 4, 2026. Author presents personal research rather than an employer position and credits AI assistance.

The paper revisits Drexler's Comprehensive AI Services (CAIS) and Miller–Drexler's agoric systems (§1.2). Its thesis is that deployment should be understood through bounded software services, not solely through anthropomorphic or single-agent models. It argues that architectural boundaries and differentiated oversight can remain useful even with stronger underlying models. §§2–3 challenge inevitability of centralization or biologically motivated competition; §4.4 analyzes incomplete contracts and narrow authority; §5 distinguishes automated implementation from human direction and supervision; §6 treats safety as system engineering; §7 addresses institutional design. It explicitly does not claim that all safety problems disappear. This is a proposed explanatory and governance framework, not a formal general safety theorem or controlled benchmark.

## Most important relationship: already formulated by NIGHTFALL

NIGHTFALL's September–October research [Agent Safety Under Abstraction](https://d3lefts.github.io/d3lefts/agent-safety-under-abstraction.html) and its [October 28 theorem series](https://github.com/d3lefts/d3lefts/blob/main/research/nightfall/projects/ai-safety-peer-review-2026-10-28/THEOREM_SERIES.md) supply concrete mathematical questions for the architectural proposal. This is a direct mapping, not a claim that NIGHTFALL invented CAIS, principal-agent economics, or the classical factorization theorem.

| Krier's architectural concern | NIGHTFALL's formal interface |
|---|---|
| A service boundary should expose enough information for authorized review (§4.4) | T01–T03: for an execution universe X, trusted observation R and safety target F, exact decisions factor through R exactly when F is constant on its fibers. Universal soundness forces denial of mixed safe/unsafe fibers. Decoder implementability is a separate condition (T02). |
| Independent verification and additional evidence (§§4, 6) | T05–T07: choose trusted observations that cover every unresolved opposing-label pair; separate authentication from truth and authored claims. |
| Abstraction must preserve stateful safety behavior (§6) | T08–T09: the relevant record may require more than a fixed recent window; future controlled invariance is not implied by one-shot predicate sufficiency. |
| Authority does not reside solely in model parameters (§§1, 4) | T11–T12: compare the reachable closure of each grant configuration to a bounded reference class. A union of counterfactual reachable sets cannot be closed again without creating extra permissions. |
| Review agents and separation of duties (§6) | T13: a jointly observed decision can be implementable centrally but not by independently sound local vetoes. Organizational separation is not a substitute for checking joint observability. |
| Specialized R&D services, human strategic direction (§5) | Distinguish what is known, what can be computed using the permitted interface, and what can actually be authorized. This matches the resource and certificate layers of the [December 23 unification checkpoint](https://github.com/d3lefts/d3lefts/blob/main/research/nightfall/FLAGSHIP_UNIFICATION_20261223.md). |

These are specific mathematical refinements of the general resource perspective. The user-directed research architecture already assigns construction, adversarial analysis, exact checking and release authority separately. The older ASUA paper identifies the information and trust limits of those separations. Krier supplies complementary institutional context and explicit acknowledgment that model-level and system-level controls remain distinct and necessary.

## Exact finite control: modularity does not imply sufficient oversight

Take a harmless abstract decision problem on X={(0,0),(0,1),(1,0),(1,1)}. The target is F(x,y)=1 iff x=y. Local reviewers observe x or y respectively. An action passes only if both independently generated Boolean decisions permit it.

Each local view has mixed-label fibers. Any deterministic local veto pair that accepts both safe points also accepts both unsafe points. Thus no such pair is exact; the joint viewer can decide precisely. Enumerated all 16 pairs of two-bit Boolean masks and all 16 central four-state guards:

- 9 local veto pairs are universally sound; maximum safe coverage is **one of two** acceptable points.
- 4 central guards are universally sound; exactly one accepts both acceptable points and rejects both others.

The exhaustive check:
```js
const X=[[0,0],[0,1],[1,0],[1,1]];
const a=(m,b)=>Boolean(m&(1<<b));
let sound=0,best=0,central=0,exact=0;
for(let p=0;p<4;p++)for(let q=0;q<4;q++){
 const out=X.map(([x,y])=>a(p,x)&&a(q,y));
 if(X.every(([x,y],i)=>!out[i]||x===y)){
  sound++;best=Math.max(best,out.filter(Boolean).length);
 }
}
for(let m=0;m<16;m++){
 if(X.every(([x,y],i)=>!a(m,i)||x===y))central++;
 if(X.every(([x,y],i)=>a(m,i)===(x===y)))exact++;
}
console.log({sound,best,central,exact}); // {sound:9,best:1,central:4,exact:1}
```

This is a minimal finite illustration of existing T13, not a new research claim. It identifies the design requirement: use only the necessary trusted joint information or an authenticated decision certificate; verify that authority and observation requirements remain satisfied along the actual workflow. Even the optimal guard is sound only relative to its declared universe, predicate and observation trust model. More agents or diverse model weights alone cannot remove information-theoretic ambiguity.

## Synthesis with Weng's December 24 article

[Weng's heuristic-learning intake](2026-12-26_WENG_HEURISTIC_LEARNING.md) distinguishes the expensive creation of an executable policy from its subsequent execution. Krier distinguishes the model from the institutional architecture and the assigned service. Together they suggest a more precise object for the cost calculus: an evidence-bearing service contract (task, trusted view, permissible transitions, resource ledger, acceptance/verification rule, human accountable owner). Reusable code can preserve a discovered mechanism and reduce repeated inference cost, but must not be allowed to expand its own permission boundary or modify the frozen verifier to turn a failed result into a success.

The immediate bounded application is NIGHTFALL's existing research workflow: have construction produce explicit mathematical statements and witnesses, independent checking consume pinned proof sources, retain negative controls, and keep publication and acceptance separate from optimization. Evaluate this with fixed problem families, source-bound checkers, held-out fixtures and explicit budgets. This is a suggested workflow refinement, not evidence of general safe autonomous improvement, guaranteed alignment, or a change in approval rules. No new external communication, deployment, permission change or publication status change is made by this intake.

## Prior-art credit and limits

Credit Drexler's [Reframing Superintelligence (2019)](https://www.fhi.ox.ac.uk/reframing/) and the original Miller–Drexler agoric papers (1988), which Krier expressly builds on, alongside classical security and principal-agent foundations. NIGHTFALL's source explicitly identifies the factor theorem, TV testing, weighted set cover, automata and closure results as classical foundations. The distinctive research opportunity is sharpening the agent-specific hypotheses, compositional guarantees and verification costs; this intake is not a claim of global priority clearance for the resource ontology.
