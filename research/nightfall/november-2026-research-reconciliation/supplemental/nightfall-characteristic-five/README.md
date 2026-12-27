# Squared binary-cube capacity in characteristic five

Read characteristic_five.md for the affine square-observation model, the proof that the maximum number of binary generators in F_(5^r) is 2r−1, the comparison with the central-symmetry counting bound, and attribution to the pentagon positive kernel. The supplied AI referee independently rederived both bounds. Global originality of the equality-case application remains open.

From this directory, run with a standard Python 3 installation and assertions enabled:

```sh
sha256sum -c SHA256SUMS
python3 check_five.py | diff - results.json
python3 check_collisions.py | diff - collisions.json
```

The quadratic-weight calculation and the opposite-pair counts are exact. The program covers all basis-normalized rank-two extremal proper cubes, and checks construction sizes through rank seven. The written argument covers all ranks.
