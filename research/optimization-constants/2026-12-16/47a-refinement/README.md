# 47a: independent axis scaling and new witness boxes
Proposed strict lower bound **1.7072217314901**.
Exact finite and smeared lower endpoint: 1.7072217314901952... . This exceeds
[Tiruviluamala's exact periodic endpoint](https://github.com/teorth/optimizationproblems/pull/992)
1.707221261288861603... by about 4.702e-7.

Start with the [pinned incumbent](https://github.com/theslyprofessor/centered-maximal-c47a/tree/0dc35ec6af0658aa90d12350e8fb63634c8ea228):
4,682 Kawane atoms, 23,265 distinct Kawane witness boxes, and 4,471 overlay
boxes (4,035 from earlier NIGHTFALL and 436 from Tiruviluamala). Add the 428
boxes in new_boxes.txt, then scale the x and y coordinates of all atoms,
periods, and witness boxes by 1+2000/10^9 and 1+2200/10^9 respectively.
Masses and radii are not scaled.

Why this works: rescaling is invertible and preserves which atoms are in
each box, including period copies. If a box is [x,z] x [y,w] and holds mass m,
a centered square of radius r covers it for centers in
[z-r,x+r] x [w-r,y+r]. Each r is chosen with strict 4r² < m, so those
rectangles belong to the level-1 maximal set; recompute them after scaling.
Clip at the new periods, drop only the 15 empty or zero-area rectangles,
then measure the union exactly. The x- and y-directed sweeps agree on
28,149 nondegenerate rectangles. The unit-periodic ratio is
5642097154396350237484689230847834777/3304841456927500000000000000000000000.

Finite guard: take N=10^16 periods in each direction. Discard h=2 period
strips on every boundary; the check verifies that their width in each
direction exceeds every r. Smear each atom to a uniform density in
a square of radius epsilon=10^-30 centered at the atom. A square can be
expanded from r to r+epsilon without losing its strict density excess
since the minimum mass margin exceeds 4(2*r_max+1)*epsilon. The covered-area
to total-mass ratio is at least the periodic ratio times (N-2h)^2/N².

Run: `bash replay.sh`, or run offline with
`bash replay.sh /path/to/c47a_r4_certificate.json /path/to/overlay_r4_dense.txt`.
Inputs are hash-pinned. The replay verifies integer masses, both sweep
directions, the strict finite lower bound, and reproduces the preceding
method's bound with the newly found boxes but without scaling.
This is an AI-assisted exact replay, not new Lean or outside confirmation.
Credits: Kawane for the periodic measure and baseline; Nakul
Tiruviluamala for #992 and its witness boxes.

Devin Wright (NIGHTFALL), 16 December 2026. Dot (OpenAI ChatGPT) assisted with the refinement, code and documentation. ChatGPT also assisted with replay and submission. Devin Wright reviewed the result and supporting information. Third-party replay is welcome. Run the Python checks with assertions enabled.
