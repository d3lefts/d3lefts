# Three-adic composition and the width of an observation

NIGHTFALL Research · Supplement 2 to Determination Under Evolution 19.2 · 26 December 2026 · draft 1

## Start here

Open NIGHTFALL_3adic_Lab.html locally in a browser with JavaScript and BigInt. It works offline. Start with the five-call word. Use Play or the left and right buttons. At the last step, only outputs beginning with zero survive the quiet branch. A click at any earlier step has already supplied two clean wires. Switch to the seven- and ten-call tests. In 27 cells or 18 calls, turn the cube and select an address to replace the active step. The separate address selector can reach hidden cells. Nested displays three successive layers of the unguarded pair subset. The lab evaluates ideal branch arithmetic.

Open NIGHTFALL_3adic_Cube.glb in a glTF 2.0 viewer. Its 5,832 cubes represent all words of length three over the 18 guarded calls. The first layer determines the color. Green means always, blue means after quiet, and purple means after click. Gold highlights the two-step prefix 120 102. Visible axes use (x,z,−y) to place the mathematical z coordinate upright. The drawing is an exploded Euclidean view of finite prefixes. The actual 3-adic metric is given on page 2 of NIGHTFALL_3adic_Composition.pdf.

The proof distinguishes three resources. Full prefix generation costs three digit writers within a measure constraint. Uniform high-accuracy programming at one guarded action per step costs three ternary streams in the open-slot experiment. The addressed processor can reuse a single type of binary quantum instrument with scratch space and classical control. There is no fixed physical minimum of three under changes of interface. The exact three-wire preparation schedule is a separate result.

## Replay

Use the root directory of the unzipped package. All modes check SHA256SUMS first and put temporary output in a fresh directory. The checks do not need network access when the dependencies are present.

~~~sh
bash replay.sh core
bash replay.sh lean
bash replay.sh paper
CHROMIUM=/absolute/path/to/chromium bash replay.sh viewer
GODOT=/absolute/path/to/godot bash replay.sh solid
~~~

Use `bash replay.sh all` with both environment variables set and Lean configured to replay all modes. The recorded versions were Python 3.12, SymPy 1.14.0, Node 24.24.0, GCC 14.2.0, Lean and Mathlib 4.36.0, pdfTeX 1.40.26, Chromium 143 with Playwright and Godot 4.8. The paper uses pdfLaTeX, Latin Modern, microtype, TikZ, geometry, booktabs, fancyhdr, mathtools and hyperref. The two PDFs can vary across different TeX installations. Use a Lean environment with the compiled Mathlib imports on LEAN_PATH. No Lean cache is bundled.

* core compares an exact integer traversal, independent tensor calculations, the interactive arithmetic and the binary scene with the saved outputs.
* lean compares eleven declarations and their printed axiom sets. These cover the prefix and composition formulas, quiet matrix identities under explicit coefficient equations and scalar bounds. They do not certify the full manuscript, the C++ traversal or any hardware.
* paper runs pdfLaTeX twice, checks references and compares bytes.
* viewer runs Playwright against the local HTML in three viewport sizes. Use a local Chromium executable. The executable in this test was a headless build. The test uses an isolated temporary copy of the viewer with no external scripts.
* solid imports the model through Godot in addition to the format and geometry checks in core.

The optional search program is the discovery method for the ten-call candidate. It uses NumPy and a split search on row spaces with i mapped to 5 modulo 13. Run python3 search.py 13 5. Its result is superseded for certification by the direct Gaussian-integer traversal in exhaust.cpp. The finite-field calculation alone cannot certify an exact zero over the complex numbers.

The source and all internal receipts are bundled for adversarial review. Read Research_record.md for the assumptions, alternative attempts, scope and changes. The original reader and first observation supplement are preserved separately.
