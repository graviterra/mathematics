# Permutation cycles and ground-state symmetry at a return in total spin

**Research preprint · Second edition · 18 December 2026 · Graviterra / TetraStereo · Awaiting peer review**

[**Read the paper · 20 pages**](manuscript.pdf) · [Compare the rings](https://www.graviterra.org/spin-return) · [Download the package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/spin-return/2026-12-18-v2/reproduction.zip) · [LaTeX](manuscript.tex)

Two eight-site rings have the same sequence of ground spins. Only one returns with opposite reflection parity. The difference is decided while a triplet lies below both singlets. Both give the same ground dimensions and singlet counts. Their final mirror traces have opposite signs.

**The reconstruction theorem in Sections 06–11** starts from the orders of a labelled family of signed-row lattice quotients, the exchange weights and a common finite action on sites preserving those weights. For any finite spin-½ exchange network these data determine the ground energy and the symmetry representation with every multiplicity. Mixed moments determine whether a specified spin returns. The proof covers ties and absent labels.

[Read the reconstruction proof](docs/papers/spin-symmetry-return/lattice-reconstruction.md) · [General theorem](TetraStereo/Combinatorics/UniversalSpinNetwork.lean) · [Eight-site specialization](TetraStereo/Combinatorics/UniversalSpinRing.lean) · [First edition](https://github.com/graviterra/mathematics/blob/main/preprints/spin-return/2026-12-18/manuscript.pdf)

| Question | Where to look |
|---|---|
| What is proved in Lean? | [Proof guide](docs/papers/spin-symmetry-return/README.md) and [bounded build instructions](docs/BUILDING.md) |
| Which parts were already known? | [Exchange and spin precedents](docs/papers/spin-symmetry-return/loop-precedent.md) and [mathematical precedents](docs/papers/spin-symmetry-return/math-precedent.md) |
| Can any level be missing? | [Verification audit](docs/papers/spin-symmetry-return/verification-audit.md) and [reference outputs](verification/) |
| What if the ground dimension changes? | [Intertwiner criterion](TetraStereo/Combinatorics/UniversalSpinUnitary.lean) |
| What exactly do lattice classes count? | [Integral quotient](TetraStereo/Combinatorics/UniversalSpinIntegral.lean) and [independent Smith test](validation/check_spin_seam.py) |

The Lean proof constructs the spin operators and compares the entire ground spaces up to equivariant isomorphism. It gives an exact mathematical characterization using classical choice. The phase boundaries and particular ground sectors depend on separate polynomial calculations. No experimental assignment or historical priority is claimed.

## Reproduce this edition

Extract the ZIP and work inside the extracted `spin-return` directory. Open `interactive.html` in a browser to try the controls locally. The verification scripts need Python and SymPy. We used Python 3.14.4 and SymPy 1.14.0.

~~~sh
sha256sum -c SHA256SUMS
python3 -B validation/check_spin_symmetry_return.py
python3 -B validation/check_spin_symmetry_triple.py
python3 -B validation/check_spin_cycle_moments.py
python3 -B validation/check_spin_crosscuts.py
python3 -B validation/check_spin_seam.py
python3 -B validation/check_spin_row_convention.py
~~~

Compare the six outputs with the [recorded results](verification/). The last script demonstrates why it matters which rows generate the lattice. Adding one pair of opposite rows to a five-by-five example preserves the span but removes a class.

## Check the formal proof

The [input hashes](verification/inputs.sha256), [plan](verification/plan.txt), [kernel checks](verification/kernel-checks.txt), [external revisions](verification/dependencies.tsv) and [build log](verification/build.log) document the isolated rebuild of 27 research modules and the checker. All nine external checkouts were clean and their compiled artifacts were cached.

Read the [bounded build procedure](docs/BUILDING.md). Only in a fresh standalone extraction, initialize the planner's index with `git init -q` and `git add -N -- TetraStereo`. Inspect the selection first.

~~~sh
sha256sum -c verification/inputs.sha256
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalSpinRing
~~~

Expect 28 selected modules. For an actual build use the helper inside an enforced aggregate memory limit covering all descendants. We used Lean 4.28.0, a 4 GiB limit and zero swap.

[Full Stereolib source guide](https://github.com/graviterra/stereolib/blob/main/docs/research-notes/spin-return.md) · [Earlier six-site experiment](https://www.graviterra.org/v6-reentry)
