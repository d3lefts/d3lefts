# Jiayi Weng — Beating Neural Nets with Code
External research intake · 2026-12-26 · author: Jiayi Weng · empirical work, not a NIGHTFALL original result

## Provenance and scope

[Article](https://trinkle23897.github.io/beating-neural-nets/), dated 2026-12-24. [Public repository](https://github.com/Trinkle23897/beating-neural-nets), pinned for this intake to [d1c37af19803ffea5ce31afa7b1e4ea334c52d10](https://github.com/Trinkle23897/beating-neural-nets/commit/d1c37af19803ffea5ce31afa7b1e4ea334c52d10), latest observed commit dated 2026-12-26. The author credits coding models 6.2 and 6.3 Astra for the experimental programs. The research question is whether model-guided program search can produce competitive learned policies that do not require a neural network or language-model calls at deployment. The article's claims about general intelligence are conjectural, not experimentally established.

## Independent archive recount

Read pinned source and results directly. Independently parsed the CSVs and independently decompressed the two gzip prediction files (checked gzip CRC32 and uncompressed length). Computed the following from the archived observations, not by running the trained policies anew.

| Experiment | Recomputed finding | Scope |
|---|---|---|
| Atari, [opening records](https://github.com/Trinkle23897/beating-neural-nets/blob/d1c37af19803ffea5ce31afa7b1e4ea334c52d10/results/atari-openings.csv) and [comparison table](https://github.com/Trinkle23897/beating-neural-nets/blob/d1c37af19803ffea5ce31afa7b1e4ea334c52d10/results/atari57.csv) | 3,472 episodes, 112 distinct game/input groups of 31 openings. All 57 tabulated means agree at printed precision; 53 wins/2 ties/2 losses versus the earlier heuristic; 19/1/37 versus Agent57. | Different evaluation protocols across the comparison sources; not a general victory over deep RL. |
| MuJoCo, [paired-summary table](https://github.com/Trinkle23897/beating-neural-nets/blob/d1c37af19803ffea5ce31afa7b1e4ea334c52d10/results/mujoco11.csv) | 7 wins/1 tie/3 losses against the supplied neural references. | Recounted mean comparison rows, not individual simulated trajectories. |
| ImageNet 6.3, [validation predictions](https://github.com/Trinkle23897/beating-neural-nets/blob/d1c37af19803ffea5ce31afa7b1e4ea334c52d10/imagenet/6.3/evaluation/valid.csv.gz) | 32,997/50,000 top-1 (65.994%); 41,948/50,000 top-5 (83.896%); 20.7729533 ms empirical p95; no duplicate filenames. | Author compares with AlexNet 56.5% and ResNet-18 69.8% top-1. This beats the former, not the latter. Latency measured on H200, not independently timed. |
| CIFAR-100, [predictions](https://github.com/Trinkle23897/beating-neural-nets/blob/d1c37af19803ffea5ce31afa7b1e4ea334c52d10/cifar100/predictions.csv.gz) | 5,000 validation and 10,000 test predictions: 7,554 and 8,115 correct for the 760-byte and 1,704-byte test scripts respectively. Inspected both scripts and counted their source lengths. | Source length is not total algorithm description length or computational cost; imported PyTorch, dataset and GPU libraries are substantial. One reported run for 81.15%, not a matched multi-seed superiority claim. |
| Go, [results](https://github.com/Trinkle23897/beating-neural-nets/blob/d1c37af19803ffea5ce31afa7b1e4ea334c52d10/results/go.csv) | 1,818 summary rows. 6.3 selected policy vs Pachi 384/512; GNU Go 279/512; KataGo (one visit) 64/512; cold start vs Pachi 1/512. Direct 6.3 vs Pachi 6/32. | The held-out policy beats its author in that particular match comparison, not arbitrary neural Go programs. |

The author provides code, fitting procedures and more detailed records in the repository. Our checks corroborate reported archive arithmetic and data integrity, not source authenticity beyond the pinned revision, data collection, full model refits, game legality or independent evaluation. Existing verifier [verify.py](https://github.com/Trinkle23897/beating-neural-nets/blob/d1c37af19803ffea5ce31afa7b1e4ea334c52d10/verify.py) separately documents a standard-library recount. The four additional vision benchmarks favor the from-scratch CNNs in the published comparison. Some Atari starts enter development, sticky actions are disabled in the headline table, and model search, fitting, and test costs differ.

## Mechanisms worth importing

1. **Separate program synthesis from program execution.** A candidate program is an executable hypothesis. Model calls during discovery are distinct from runtime information and action costs. An improvement must be measured against the prior program, with the evaluation contract fixed.
2. **Expose intermediate information.** Fisher-vector/statistical feature maps and regularized linear solves supply an explicit observable representation; the class-score reranker uses patterns of other classifier scores to distinguish genuine matches from false alarms. The tiny CIFAR scripts still invoke expensive tensor, convolution, linear-algebra and kernel operations. Their apparent compactness is not a universal measure of intelligence.
3. **Preserve local changes with regression evidence.** The Go study uses local pattern tables, tree search and game-generated feedback; search produces expensive information which can be stored and reused by a frozen policy. The historical improvement curve is meaningful as experiment lineage, not evidence of unrestricted recursive improvement.
4. **Resource accounting and held-out evaluation.** Track separately source size, dependencies, learned state, training/search compute, test-time computation and sample access. Use disjoint development and final evaluation indices where possible; preserve failures and competitor baselines.

## Transfer into NIGHTFALL's existing calculus

This work is empirical evidence relevant to the distinction already formalized in NIGHTFALL's research program: representation, direct observable information, compositional closure, task sufficiency, and cost of obtaining a certificate are different objects. For a fixed task family, let a policy p induce the observation/action map O_p, and let the target be a validated solution or performance record T. Equivalent behavior on the development record identifies only a quotient of candidate programs, not equivalence on unobserved inputs. Source edits change the realization; regression tests interrogate it; a held-out evaluator constrains the remaining equivalence class. The code-versus-weights boundary is therefore not an invariant of task sufficiency.

The closest application is our computational optimization frontier: treat each candidate improvement as a source-pinned executable operator over exact problem data, require a separately implemented certificate checker, measure each accepted operator on new family instances without changing the evaluation contract, and retain both success and failure lineage. Keep **discovery cost**, **execution cost**, and **proof/certification cost** distinct, as in A Structural Theory of Optimization and Certification. Unlike a benchmark score, a rational or formal mathematical witness needs its actual proof obligations discharged; repeated evaluation alone never promotes a result to a theorem. This is a proposed bounded research methodology, not a claim that the article proves a universal realization or complexity theorem.

For evaluation of our own tools, prefer a fixed small suite of already-solved instances with hidden verification fixtures, a frozen baseline, a human-controlled budget and held-out testing. Compare directly executed heuristics, reusable templates and existing certified algorithms under identical information and compute charges. Do not confuse benchmark-specific performance or program compression with a proof of general intelligence.

## Exact source records

- `results/atari57.csv`: Git blob `4d49c8521bffa53f38a83e08cb5867cfdd8406e0`
- `results/atari-openings.csv`: `156b994a1deba733db37f9876ab3722f51b48ded`
- `results/mujoco11.csv`: `1a94f7acdd45f6d9ba35db94e91e3da8890064e4`
- `results/go.csv`: `543aa57575e7a35c3827c18167cffd6d4a764e0c`
- `imagenet/6.3/evaluation/valid.csv.gz`: `c5475effa4f6166c5979a11e1a56f2cc46c95bb8`
- `cifar100/predictions.csv.gz`: `eb8d1956203e6c6ddc6536fe1bfff179bbf97f3a`
- `cifar100/compact/75.py`: `2290c8de61a6d0a0eca0b4b1341292145d097761`
- `cifar100/compact/81.py`: `b29536d72aabee2d76e41a11f93729d0b1af17c4`
- `verify.py`: `6e0d2aef21e3ce74bdc0ffea265bc04e1ad62284`

No code, weights or third-party datasets copied into NIGHTFALL; links preserve attribution. No research claim, manuscript or proof-passport status changed.
