# NIGHTFALL 38a: selective length transport for square-lattice self-avoiding walks

**Proposed lower bound: `2.6333075`.** Benchmark: [Sonny's #922](https://github.com/teorth/optimizationproblems/pull/922), with exact endpoint 2^64/7005181359400581633. This is a refinement of that certificate, not a new walk family. It leaves the three-crossing seam decoder and parameters (19,18,4,14,64) unchanged, uses its pure seam renewal only, and omits non-seam refilling.

Let S=2^56, q₀=7005181359400581633, and p be the integer in `q`. The proof checks at x=p/2^64 and yields a strict lower bound `2^64/p`, which strictly exceeds the printed decimal.

## How the retarget works

If a nonnegative polynomial P is supported in degrees at most n, and 0<x<x₀, then

    P(x) ≥ (x/x₀)^n P(x₀) ≥ max(0,1−n(1−x/x₀)) P(x₀).

**Only apply this to the finite subfamilies underlying the lower endpoints**, not to the infinite-height generating functions. The original upper endpoints are used at x₀ to subtract full excluded classes. In particular, if B_w^lo bounds the weight of height-truncated bridge graphs and R_w^hi bounds the weight of all reducible graphs of that width, then max(0,B_w^lo−R_w^hi) still bounds the irreducible part of the height-truncated family. The same argument applies to C_w with interior single crossings excluded (F_w), then with earlier eligible seams excluded (V_w), and to A_d U with all earlier single crossings and seams excluded (K_d U). The product upper bounds in those subtractions need not themselves have a length cap. The input U is one fixed nonnegative vector; multiplying by its exact constant entries does not add any degree.

### Audit of the coarse length caps

Read the sources at the pinned revision. A row has w vertices for the strip engine, or d for the transport engine. The complete objects have degree two at occupied vertices when the boundary half-edges are included, so total internal edges cannot exceed the number of occupied vertices. Allow separate fixed allowances for the port-edge weights.

- **B_w:** In `strip_bc_exact.cpp`, the lower branch starts at the empty state and takes at most H=40w+120 forward iterations and H backward iterations. `run_one_side` joins the lower and upper histories with one plug row. Thus at most 2H+1 rows are represented in each term, and w(2H+1)+8 bounds the degree including the ports. This applies to its irreducible subfamily I_w.
- **C_w(a,b):** The same two outer histories are used. In `run_one_side`, the first insertion row, successive lower scan and the b−1 extra adjoint rows add at most a+b+1 rows between them, including all insertion and plug rows. Disk tiling forms the same dot products; it does not extend the histories. Hence w(2H+a+b+1)+8 bounds the degree for C, and for its two subfamilies F and V.
- **A_d U:** In `kernel_a_stream.cpp`, the lower `solve_fixed_point_r0` returns before upper fixed-point closure, with no more than T=40d+160 additional rows. Each completed term in `accumulate_one_matrix` is a dot product of two partial histories. The `BaseScan` factor uses one `h0_0` history. Its partner uses one `h0_0` history and at most one `h0_3` closure (the closure of `src3`), for at most 3T repeat rows altogether. Outside those closures the `age,a,cd,k` scans are bounded by G; the left port ages and the matching reflected scan keep each lower history within its two port gaps. The deliberately larger allowance 8G+16 covers the explicit age, gap and insertion rows, including the one-row emission/projection calls within those scans: each term follows a single chronological row path, not all loop branches. Thus d(3T+8G+16)+12 bounds the degree, including the six boundary ports, both reflection orientations and both storage modes. This bound remains true after removing the excluded fragments in K_d U.

Edges, not orientation state changes, are counted. Even if an iterate stops early, these caps apply. The scripts check both a linear retention factor and an outward-rounded power enclosure, using the same certified inputs.

### Selecting what to recalculate

We reran full exact outward strip evaluation for spans 1 through 15, and the exact small-kernel recursion for K_d U through d=10 at the **new** fugacity. The remaining spans/kernels and all leading-seam V vectors reuse the pinned enclosure via the length bounds above. This avoids regenerating the widest strips or the largest seam kernels just to move x a little. No fresh transfer-engine run is claimed for those inherited rows.

With the resulting lower vectors, check the componentwise relations (U here denotes the normalized original vector)

    w ≤ V + K w,    (1−r)w ≤ V,    w = f U/S

in normalized units. Then b_k ≥ (1−r^k)w by induction. The exact disjoint-family mass (plain bridges + one-seam family + finite-stage multi-seam family) exceeds 1. The finite support of the transported and regenerated lower families and the unchanged decoder imply the strict connective-constant lower bound by irreducible-bridge renewal. The second synthesis re-evaluates the degree transport with powers rounded down using 96-bit integer arithmetic, retains unrounded dot products in the final mass, and rejects the early-stage control.

## Replay

- `./replay.sh`: fetch Sonny's immutable source and tables, hash-check them, run the original integer verifier, and check the new frozen receipt using the supplied fresh data. Requires Bash, curl, sha256sum, tar and Python 3.10+.
- `./replay.sh --regenerate`: additionally compile Sonny's engines and reproduce all fresh tables at the new fugacity (requires GCC with OpenMP and a few minutes). The generated tables and input vectors must match the shipped hashes. Input vectors are deterministically reconstructed and checked against their archived hashes, not duplicated in the ZIP. The large old tables are pinned inputs, not newly regenerated.
- `FROZEN.json` gives the exact dyadic numerator, scaling witness, stage and minimum integer slack. There is no new Lean proof or third-party replay.

Credit: Sonny for the original decoupled-width implementation/certificate, Jandhyala for the seam refinement, Kawane for the partition and contraction, and Kesten and Jensen for irreducible-bridge renewal. See the retained upstream attribution and MIT notice; the baseline replay also checks Sonny's optional Gu-style extension, which is not used in the new claim. AI assistance was used for the mathematical refinement, computation and replay preparation.
