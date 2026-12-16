# Upstream Mathematical Attribution and License Notices

All source code, data tables, and verification scripts in this bundle are clean-room
implementations authored by Sonny under the MIT License (`LICENSES/MIT.txt`), with
zero external precomputed strip tables imported.

This work builds on the mathematical framework of Kesten's irreducible-bridge renewal
and recent square-lattice SAW lower-bound literature, whose licenses and archives are
acknowledged below:

1. **Iwan Jensen (`[Jen2004-lb]`)**
   - *Improved lower bounds on the connective constants for two-dimensional self-avoiding walks*,
     J. Phys. A: Math. Gen. 37(48) (2004), 11521-11529.
   - Established Kesten irreducible-bridge renewal via finite-lattice transfer matrices.

2. **G. Du (`[Du2026-38a]`)**
   - *Span-20 infinite-height transfer-matrix lower bound (262937/100000 = 2.62937) for the square-lattice connective constant*, December 2026.
   - Repository commit: `19738a21e918d8fcfc4a297410e9de1b97db4e6d` (`math-optimization-problems/c38a-connective-constant`).

3. **Vamshi Jandhyala (`[Jan2026-38a]`)**
   - *A lower bound for the square-lattice connective constant from three-crossing seams*, 13 December 2026.
   - Zenodo archive: `https://doi.org/10.5281/zenodo.25169303`.
   - License: Text and data CC BY 4.0; programs and Lean code MIT.
   - Introduced the three-crossing seam renewal decomposition and subsolution inequality.

4. **Alex Gu (`[Gu2026]`)**
   - *A lower bound for the square-lattice connective constant*, 14 December 2026.
   - Repository commit: `9f15ec1978cc1089a41b3307a9f68991ff7f0133` (`FireflySentinel/optimization-constants-llm-experiment/saw-connective-constant`).
   - Introduced non-seam end-extension and middle-gap refilling under fixed external connections (Section 4), adapted here at exact fugacity ($h = 1$) with zero marked-length derivative penalty.

5. **Reid Ryo Kawane (`[Kaw2026-38a]`)**
   - *Improved rigorous lower bound on the square-lattice SAW connective constant: mu > 2633/1000*, December 2026.
   - Zenodo archive: `https://doi.org/10.5281/zenodo.25250729`.
   - Introduced the decoupled-width three-crossing seam-renewal partition ($M_C \le M_B \le M_C + s$) and constructive finite-stage contraction $(1 - r^k) w \le b_k$.

6. **Tejasvi Singh Tomar (`[Tom2026]`)**
   - *An upper bound for the connective constant of the square lattice*, 15 November 2026.
   - Zenodo archive: `https://doi.org/10.5281/zenodo.24644908`.
   - Cited for the live upper bound comparison on Tao Row 38a.
