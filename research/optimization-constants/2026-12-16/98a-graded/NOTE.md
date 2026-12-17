# A graded final patch for the 98a sweep

**Claim.** $C_{98}=\liminf_{n\to\infty}F(n)/n \ge M = 115613761369791803/73728000000000000 = 1.5681119977456\ldots > 1.5681119977.$

## Construction

Everything outside cell $(90,90)$ (indexed from zero) is the construction of [Pre2026c]
(Prellberg, merged PR #967): Kawane's $96\times96$ table and clock (`v96_c98a_record.dat`), heights
scaled by $\lambda = 1.00000073$, swept in clock order.

Inside cell $(90,90)$ (base height $\rho_0 = 6065\cdot10^{-5}$), split the cell into $32\times32$
subcells of side $1/3072$. The file `patch.json` lists 145 subcells $Q_1,\dots,Q_{145}$
(indices $(a,b)$, $0\le a,b<32$, subcell $[90+a/32,\,90+(a+1)/32]\times[90+b/32,\,90+(b+1)/32]$ in cell units)
with integer excesses $e_k$ in units of $10^{-5}$.

* Sites outside $Q_1\cup\dots\cup Q_{145}$ get mass $\lambda\rho/n$ and are visited first, in clock order.
* Then the sites of $Q_1$, then $Q_2$, ..., then $Q_{145}$ (any order inside a subcell), each site of
  $Q_k$ with mass $(\lambda\rho_0+e_k\cdot10^{-5})/n$. Sites on subcell boundaries are omitted.

The total mass is $Mn+O(1)$ with
$M=\lambda\cdot1445165795/921600000+\sum_k e_k\cdot10^{-5}/3072^2$, $\sum_k e_k = 5291163$.

[Pre2026c] uses one rectangle of area $1/196608$ at height 1 (excess $0.9393$ over $\lambda\rho_0$),
total excess $4.778\cdot10^{-6}$. Here the excess is spread over 145 subcells
(about 14% of the cell, the part where the full-chord integral is below 1) with heights chosen by
convex optimisation, total excess $5.607\cdot10^{-6}$. The largest excess is $2.74646$.

## Why it works

We use Theorem 2 of [Pre2026a] exactly as [Pre2026c] does: site masses $O(1/n)$, line loads $A<2$,
and earlier-pair coefficient $\|Y_p\|^2=(3/\pi^2)\int_0^\pi Y_p(\theta)^2\,d\theta<1$ uniformly, where
$Y_p$ is the chord integral of the earlier mass through $p$ ([Gu2026] §3 reduction, ties counted).

1. **Sites outside the patch.** Their earlier mass is contained in the earlier mass of the original
   sweep (the patch moved to the end; heights outside are unchanged). The inherited angular maxima of
   Alswek123 and Kawane give $3\lambda^2K/\pi_0^2<1-10^{-8}$, as in [Pre2026c].
2. **Sites in $Q_k$.** The earlier mass along any line is at most the table
   $T_k=\lambda\rho+\sum_{j\le k}e_j\mathbf 1_{Q_j}$ (later patch sites counted at $\lambda\rho\ge0$,
   all of $Q_k$ counted). So $\|Y_p\|^2\le\|\mathrm{chord}_{T_k}(p)\|^2$. $T_k$ is a nonnegative
   piecewise-constant table on a grid, so the convex majorant of [Gu2026] §5 applies: write the
   chord in each of four slope charts as $\sum_c c\,[m(x-X)+Y-y]_+/m$ over corner coefficients $c$,
   keep positive terms, replace each negative term by its branch active at the box centre. The
   majorant is nonnegative and convex in $(X,Y)$, so its squared $m$-integral is maximised at a box
   vertex. Both checkers cover each $Q_k$ by boxes of side $2/(96\cdot256)$, quartered where needed,
   and certify $3\cdot(\text{bound})/\pi_0^2<1-10^{-8}$ with $\pi_0=3.14159265$.
3. **Line loads.** Exact loads of the base table for all primitive directions of height $\le4$:
   global maximum $9599039/4800000$, maximum over lines meeting cell $(90,90)$
   $2902273/1920000$. The excess adds at most $\max_k e_k\cdot10^{-5}/96$ to a line. Heights $\ge5$:
   at most (largest height)/5. Hence $A\le\lambda\cdot9599039/4800000<2$.

Hence $F(n)\ge Mn-o(n)$.

## What is new and what is inherited

* **New:** the graded 145-subcell final patch (positions, order and excesses), its certification
  (two separately written exact checkers), the line-load recomputation.
* **Inherited (inputs, not re-run):** Kawane's table and clock; the six Alswek123 and five Kawane
  angular maxima for the preceding sweep; Theorem 2 of [Pre2026a]; the polygonal reduction and convex
  enclosure of [Gu2026]; the idea of [Pre2026c] of moving the final region to the very end with raised
  height.
