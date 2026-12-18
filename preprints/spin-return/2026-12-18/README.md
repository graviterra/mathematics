# Permutation cycles and ground-state symmetry at a return in total spin

**Research preprint · 18 December 2026 · Graviterra / TetraStereo · Awaiting peer review**

[**Read the paper · 16 pages**](manuscript.pdf) · [Compare the rings](https://www.graviterra.org/spin-return) · [Download the package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/spin-return/2026-12-18/reproduction.zip) · [LaTeX](manuscript.tex)

Two eight-site rings have the same sequence of ground spins. Only one returns with opposite reflection parity. The difference is decided while a triplet lies below both singlets. Weighted counts of permutation cycles recover the symmetry of the full ground space.

| Question | Where to look |
|---|---|
| What is proved in Lean? | [Proof guide](docs/papers/spin-symmetry-return/README.md) and [bounded build instructions](docs/BUILDING.md) |
| Which parts were already known? | [Exchange and spin precedents](docs/papers/spin-symmetry-return/loop-precedent.md) and [mathematical precedents](docs/papers/spin-symmetry-return/math-precedent.md) |
| Can any level be missing? | [Verification audit](docs/papers/spin-symmetry-return/verification-audit.md) and [reference outputs](verification/) |
| What if the ground dimension changes? | [Intertwiner criterion](TetraStereo/Combinatorics/UniversalSpinUnitary.lean) |
| What exactly do lattice classes count? | [Reduced selection theorem](TetraStereo/Combinatorics/UniversalSpinSeam.lean) and [independent Smith test](validation/check_spin_seam.py) |

The spin-return criterion compares representations at a specified return under a common symmetry action. The arithmetic identification uses a separate written theorem. The exact finite examples rely on polynomial calculations. No experimental assignment or historical priority is claimed.

## Reproduce this edition

Extract the ZIP and work inside the extracted `spin-return` directory. Open `interactive.html` in a browser to try the controls locally. The verification scripts need Python and SymPy. We used Python 3.14.4 and SymPy 1.14.0.

~~~sh
sha256sum -c SHA256SUMS
python3 -B validation/check_spin_symmetry_return.py
python3 -B validation/check_spin_symmetry_triple.py
python3 -B validation/check_spin_cycle_moments.py
python3 -B validation/check_spin_crosscuts.py
python3 -B validation/check_spin_seam.py
~~~

The [target inventory](verification/targets.tsv) gives the development build hashes of all 12 modules. The [combined plan](verification/plan.txt) and [progress record](verification/build-summary.txt) include the local kernel checker. The standalone planner will see a smaller total project. It should select precisely the same 13 modules. Use the [bounded procedure](docs/BUILDING.md) after initializing a Git index **only inside a standalone extraction** with `git init -q` and `git add -N -- TetraStereo`. No clean dependency rebuild is claimed.

[Full Stereolib source guide](https://github.com/graviterra/stereolib/blob/main/docs/research-notes/spin-return.md) · [Earlier six-site experiment](https://www.graviterra.org/v6-reentry)
