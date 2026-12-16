# Checking the twelve finite site models

The search treats each forbidden set as a nonnegative integer with one bit per site. A model allows a selection exactly when the selection contains none of these masks. The separate geometry proofs show why every unit configuration must obey the mask test. A selection passing this test alone need not be a unit configuration.

## Reproduce the generated Lean data

Keep `gen.py`, `nines.py` and `ten.json` together. From their directory, run with Python 3.10 or later and set `lean_dir` to the package's `lean/TetraStereo/Combinatorics` directory.

```bash
set -euo pipefail
scratch=$(mktemp -d)
python3 -B gen.py ten.json "$scratch"
python3 -B nines.py ten.json "$scratch"
for file in "$scratch"/*.lean
do
    cmp "$file" "$lean_dir/$(basename "$file")"
done
```

These byte comparisons need no Lean build. The generators use only the Python standard library. The field `points` fixes the number of sites and the model coordinates. The field `blocks` lists the forbidden sets by zero-based site index.

## What the proofs certify

* `GeoTenSearchCore` proves the bit-counting facts. `GeoTenSearch` verifies a search tree using splitting and removal. Every split explores both choices for its site. A forbidden set forces at least one of its remaining sites to be absent. A single remaining site can be dropped. With several remaining sites the verifier charges at most their number minus one, then removes them from the unaccounted sites. The verifier checks the lookup table against the entire input block list.
* `GeoTenSearchAll` imports the twelve proofs that every selection avoiding the forbidden masks has at most nine sites.
* `GeoTenNines` imports the second calculation. Regenerate a candidate list for each model, append those masks to the forbidden list and certify an upper bound of eight. Every nine-site selection must therefore contain a listed candidate. As each candidate also has nine bits, the selection equals that candidate.
* The predicate `NineSum` specifies a three-site identity. For every surviving selection, the sum of all nine positions equals three times the sum of three selected positions. A single triple works in all three coordinates. Both sides have coefficient sum nine, so the identity is invariant under any rational affine coordinate change.

The finite checks establish these implications for the twelve specified models. The [spatial argument](../CLOSURE.md#controlling-the-height) explains how general configurations reach a planar projection or one of these models.
