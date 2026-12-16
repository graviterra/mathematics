# Verification guide for reversible moves

[Research manuscript](README.md) · [PDF](universal-reconstruction.pdf) · [Build controls](BUILDING.md) · [Kernel checks](lean/TetraStereo/KernelOnly.lean) · [Target hashes](lean/checked-targets.sha256)

## What is guaranteed

An observation is one integer. It counts the starts from which every word on a supplied list runs successfully and returns. The words are tested separately from that same start. States can be renamed, while move names and inverse directions stay fixed.

The [general reconstruction proof](lean/TetraStereo/Combinatorics/UniversalMolPortReconstruction.lean) gives a family of sufficient bounds for any finite state count. The [five-word result](lean/TetraStereo/Combinatorics/UniversalMolPortDoubling.lean) proves that on at most 8,597 states, agreement on all lists of at most five words, each shorter than twice the squared state count, is equivalent to one isomorphism. The same file proves the equivalent statement for assignment counts on the specified degree-three layouts.

The [real polynomial optimum](lean/TetraStereo/Combinatorics/UniversalMolPortOptimalReal.lean) is exact for degree at most five under the constraints at all reciprocal integers from 1/2 down. The larger state bound uses the [gap](lean/TetraStereo/Combinatorics/UniversalMolPortGap.lean), [parity](lean/TetraStereo/Combinatorics/UniversalMolPortParity.lean) and [descent](lean/TetraStereo/Combinatorics/UniversalMolPortDescent.lean) proofs. The descent uses complete populations. Restricting a group action to an arbitrary sample can invalidate a parity argument. The [transfer through total systems](lean/TetraStereo/Combinatorics/UniversalMolPortFull.lean) handles this distinction.

## How to read the executable example

In [Example](lean/TetraStereo/Combinatorics/UniversalMolPortExample.lean), a single partial move sends false to true. Its inverse goes back. Compare this with a system on the same two states in which the move is always blocked.

| Test | One arrow | No arrows |
|---|---:|---:|
| Empty word | 2 | 2 |
| Forward | 0 | 0 |
| Reverse | 0 | 0 |
| Forward followed by reverse | 1 | 0 |

The example searches the one-word schedule for two states. There are 255 words of lengths zero through seven on two signed letters, plus the empty list of words. The kernel evaluates both the distinguishing case and a second case in which the endpoints of the arrow are renamed. The latter exhausts the schedule without finding a discrepancy.

The [schedule](lean/TetraStereo/Combinatorics/UniversalMolPortSchedule.lean) permits repeated words and different orderings. The [search](lean/TetraStereo/Combinatorics/UniversalMolPortWitness.lean) returns a list with unequal counts or reports that it found none. A returned discrepancy is always sound for complete input lists with each state listed once. Inferring isomorphism from a negative search requires a sufficient arity. The theorem `compare_five` supplies one concrete range. The algorithm compares two supplied systems. It does not construct an unknown transition table from a black box.

## Cost and scope

The [meter](lean/TetraStereo/Combinatorics/UniversalMolPortMeter.lean) charges a single count on $n$ states for $m$ words of total length $L$ exactly $1+n(2L+3m+4)$ arithmetic RAM steps. This assumes constant-cost transition lookup. The theorem `scan_cost` bounds the eager scan over a supplied schedule, including skipped tests. It excludes schedule generation, validation, storage costs and counter bit costs. The search grows rapidly even when the guaranteed arity is small.

The [network theorem](lean/TetraStereo/Combinatorics/UniversalMolPortBranch.lean) counts assignments to supplied binary relations. It requires one path from a root to each vertex. Existence of a chemically adequate choice of local states and constraints is a separate modeling question. No conformation, CIP descriptor or experimental molecular assignment follows solely from agreement of these counts.

## Verification record

The 36 `UniversalMolPort` modules were checked using the repository's bounded helper with a four GiB aggregate memory limit and zero swap. Each target had its build plan checked first. The source includes 171 `assert_kernel_only` checks. The accepted logical principles are propositional extensionality, classical choice and quotient soundness. These checks exclude placeholder proofs, project axioms and native evaluator trust from the checked declarations. This is focused verification of the proof sources. It does not establish historical priority, experimental validity or a repository-wide release pass.

For a local replay in the development checkout, start with the [build guide](BUILDING.md). The principal target is `TetraStereo.Combinatorics.UniversalMolPortDoubling`. The real optimization and executable example have separate targets ending in `UniversalMolPortOptimalReal` and `UniversalMolPortExample`. The repository helper uses indexed source paths, so check that its plan actually contains the requested target before relying on any run.
