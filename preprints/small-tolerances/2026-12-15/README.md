# Small axial uncertainty still permits large minimal obstructions

**Graviterra Mathematics · 15 December 2026**

A shared unit normal must stay nearly perpendicular to every supplied axis while pointing sufficiently far toward each signed carrier. One might expect a very small tolerance to make a contradiction detectable with just a few of the tests. Lean proves that no fixed number suffices in the range below.

## Choose the tolerances first

Let *t* be the minimum squared carrier agreement, with 0 < *t* < 1. Let *u* be the maximum squared axial residual. Suppose

> 0 < *u* ≤ (1 − *t*) / 100.

For every *n* ≥ 3, [all_small](lean/TetraStereo/Combinatorics/LeapPoseResults.lean#L57) gives *n* + 2 distinct tests at **those same tolerances**. Each test uses a pair of nonzero rational vectors perpendicular to one another. No common unit normal passes all the tests. Every proper subset admits one. Each single deletion has a witness that fails the omitted test while passing every other test.

For instance, set *t* = 1/2 and *u* = 1/200. These values work for arbitrarily large families. The vectors may change with the desired family size. The claim gives a sufficient interval, without saying where the largest possible interval ends.

## How the fixed thresholds survive changing the grid

The proof chooses a rational parameter close to a target real value that depends on *u*. The [rational approximation](lean/TetraStereo/Combinatorics/LeapPoseRational.lean) must be accurate relative to the grid spacing. This permits a [correction of each witness](lean/TetraStereo/Combinatorics/LeapPoseAdjust.lean) while retaining the requested tolerances. The [bridge to the orientation test](lean/TetraStereo/Combinatorics/LeapPoseBridge.lean) uses the same carrier ray in all four slots of a non-strict test.

The separate [fixed_pair theorem](lean/TetraStereo/Combinatorics/LeapPoseResults.lean#L52) works for every rational parameter *M* ≥ 4. Write *S* = *M*² + 1. The squared thresholds are then *u* = 1/(*S* + 1) and *t* = (*S* − 2)² / [(*S* + 1)(*S* + 16)].

The theorem is about rational axis and ray pairs with real witnesses. It does not require a physically realizable molecule, and it does not address zero axial tolerance. The separate embedded ring result concerns a different set of strict carrier tests.

## Verification and citation

The 12 new Lean modules contain 29 explicit kernel-authority checks. A separate Lean kernel replay matched all 59 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *Small axial uncertainty still permits large minimal obstructions*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
