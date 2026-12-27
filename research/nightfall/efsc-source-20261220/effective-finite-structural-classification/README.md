# Effective Finite Structural Classification
Devin J. Wright | Independent researcher

Build the paper with latexmk -pdf manuscript.tex.
The certification directory preserves the pinned 45-module Lean source, workflow and recorded log. See certification/README.md for replay instructions and Section 8 for the scope of the formal result.
Run python3 checks.py and python3 singleton_control.py for the elementary examples. Run python3 partition_check.py --csv regenerated.csv with SymPy installed and a fresh output path. Compare with witnesses.csv. The partition certificates concern the written degree-two argument.
