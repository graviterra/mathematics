# Complete 42-point cap screen

This screen enumerates invertible affine changes of coordinates over the ternary field for the cap in `../lower.py`. All labels are kept. Coordinates use representatives −1, 0 and 1. Frames are identified under cap automorphisms and signed coordinate permutations. Passing the slice test is necessary for a unit set. Additional tests are required for sufficiency.

## Replay

Generate `valid.bin` with the parent package. Run in an empty directory immediately below the directory containing that table. Set `here` to the absolute path of the package containing `lower.py`, `audit.py` and this `complete42` source directory. Use Python with NumPy and a C++20 compiler.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -B "$here/complete42/prepare.py"
g++ -std=c++20 -O3 -Wall -Wextra "$here/complete42/projection42.cpp" -o projection42
./projection42 >candidates 2>progress
python3 -B "$here/complete42/audit42.py"
```

Each line of `candidates` gives five zero-based indices into `forms.txt`. Each form lists five linear coefficients followed by its constant. Evaluate the form modulo three and replace residue 2 with −1. Equivalently, reshape `val.dat` as 363 by 42 unsigned bytes, convert to signed integers, select the indicated rows and subtract one.

## Why the search is exhaustive

The five independent linear forms chosen in `prepare.py` have few possible pullbacks. Three partition the cap into levels of sizes 12, 15 and 15 in some order. Two give levels of sizes 6, 16 and 20. Every affine automorphism pulls each form back to one with the same ordered counts. There are six choices for each of the first three and three for each remaining form. Across the 1,944 choices, exactly 288 maps carry the cap onto itself. They are invertible because the cap affinely spans the space.

The 726 nonconstant affine forms occur in 363 sign pairs. A frame chooses five pairs with independent linear parts. The code orders pairs in contiguous group orbits. A lexicographically least sorted frame must have least sorted prefixes. Otherwise an action decreasing a prefix also decreases the full frame, since the extra images can only lower the initial sorted entries. The first row must be an orbit minimum. An action decreasing a prefix must send some selected row to that first minimum. The recursion checks precisely these actions.

Fixing any two coordinates gives nine three-dimensional slices. Of masks with fewer than four points, only 49 triples fail the shared mask test. They are all collinear over the ternary field, which is impossible inside an affine image of this cap. The C++ screen omits those small slices. The audit includes them.

Burnside's lemma gives **22**, **777**, **40,974**, **2,427,717** and **105,649,686** independent frame orbits at depths one through five. Exactly **3,770** representatives pass the screen. The audit checks the group action, orbit counts and all **339,300** slices of those representatives. It does not independently rescreen rejected representatives or derive the unit criterion used by the parent package.
