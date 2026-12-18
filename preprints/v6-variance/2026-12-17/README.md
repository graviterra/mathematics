# Four loops and the energy variance of a six-spin singlet

**Research preprint · 17 December 2026 · Not peer reviewed**

[**Read the 13-page manuscript**](manuscript.pdf) · [Try the experiment](https://www.graviterra.org/v6-variance) · [Download all files](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-variance/2026-12-17/reproduction.zip) · [LaTeX source](manuscript.tex)

Four different rings trace the same six-spin singlet. On each ring, add the strengths of alternate edges and subtract the other three. The sum of the four squared differences divided by eight gives **both the energy variance and the smallest squared change of the twelve exchanges needed to make this state an eigenstate**. Each edge counts once. All twelve exchanges can vary independently over the reals.

The covariance matrix in these coordinates is an orthogonal projector of rank three. The four differences are the net flows at the vertices of a directed tetrahedron. This gives a way to find the unique closest balanced set of exchanges. It also explains why the answer to a counting problem on six spin sites is a known count for directed graphs on four vertices.

Of 4,096 choices of edges with unit exchange on the selected edges and zero elsewhere, 152 keep the given state stationary and 19 allow a signed ambiguity among products of singlets on retained edges. Just seven do both.

## Where this fits

[Deb and Ghosh](https://arxiv.org/pdf/1706.08787#page=21) already gave this vector as Ψ₃₈. The [precedent review](precedent.md) distinguishes earlier results on the state, the Hamiltonian and the counting problem from our twelve-exchange calculation. Historical priority for the latter remains open. The [companion note](ring-edge-singlets.md) explains which edges represent bonds and which represent magnetic interactions in several chemical models.

Section 8 checks [Torrico and Plascak, arXiv:2011.12266v1, p. 4](https://arxiv.org/pdf/2011.12266v1#page=4). No nonzero singlet can be supported on the twelve strings displayed in Eq. (23). The vector above reproduces the energy in Eq. (22). The support test cannot tell us which vector entered a numerical calculation. At the stated zero-field example this eigenstate is excited. No preparation of the state is asserted.

Sections 9 and 10 ask whether **any** singlet can have the energy in Eq. (24). The [four-plane theorem](lean/TetraStereo/Combinatorics/UniversalMolResonanceSingletPlanes.lean) gives the exact condition at any uniform field. At the parameters of [Fig. 2(d)](https://arxiv.org/pdf/2011.12266v1#page=5) this energy occurs only in one triplet at zero field. The other singlet from Eq. (22) already lies lower. This addresses the formulas in the cited preprint and leaves the authors’ intended phase labeling open.

## Reproduce the calculation

[Proofs and instructions](verification.md) · [21 checked targets](lean/checked-targets.sha256) · [Exact Python replay](check_v6_variance.py) · [Expected results](checks.txt) · [Integrity manifest](SHA256SUMS)

Start with the [variance](lean/TetraStereo/Combinatorics/UniversalMolResonanceExchangeVariance.lean), [distance](lean/TetraStereo/Combinatorics/UniversalMolResonanceExchangeDistance.lean) and [support](lean/TetraStereo/Combinatorics/UniversalMolResonanceSupportRank.lean) proofs. The package contains the local source dependencies. Matching build instructions are in [Stereolib](https://github.com/graviterra/stereolib/blob/main/BUILDING.md). The verification guide separates kernel-checked results from the exact computational checks and external identifications.
