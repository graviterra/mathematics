# 009 · Fixed-length polygons and admissible bend patterns

**Can we bend a flat pentagon while keeping one prescribed group of four sites exactly planar?** Yes. Record the sign of the oriented volume for each four consecutive sites, reading around the ring in one direction. The word `− + 0 − +` can occur. The word `− − 0 + +` cannot occur close to a strictly convex planar pentagon.

## Count the changes

Start with a strictly convex planar polygon of at least four labelled sites and keep all side lengths fixed. Delete the zeros and count sign changes, including the return from the last sign to the first.

**A word occurs arbitrarily close to the starting polygon exactly when it is all zero or there are at least four changes.** The construction keeps each prescribed zero exact. With four specified bends allowed to be nonzero and all others zero, only the two alternating patterns use all four. Five such bends admit ten strict patterns and six admit 32.

[Theorem 1](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/puckering-note.pdf#page=1) also allows any choice of up to n − 3 ring angles to stay fixed on an n-gon. Alternatively, one can keep every diagonal of a single triangulation fixed. These signs describe geometric bends. Alkene priorities and energetic stability require other information.

## How the converse works

The projected edges determine points on a second convex polygon, the polar polygon. Four alternating signs give two chords that cross. Their intersection can be written as a weighted average on either chord. The resulting dependence starts a height assignment, which can be adjusted for the other prescribed signs. The linear sign rule has a close precedent in [Karp and Williams, Lemma 3.7(ii)](https://arxiv.org/pdf/1608.08288#page=11). The [geometric step](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/P.md#p01) uses the implicit function theorem to restore the original lengths while retaining exact zeros.

## Evidence and boundary

The [fixed-projection replay](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/check_ring_torsion_signs.py) includes nonconvex and degenerate controls. It checks 37,422 word and projection combinations and constructs 11,622 exact determinant witnesses. The length-preserving converse is a written argument.

A separate [Lean theorem](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/MirrorMotionChart.lean#L105-L120) assumes coordinates in which reflection fixes one factor and negates the other. A point outside the fixed set can reach its mirror while avoiding that set exactly when the negated factor has dimension at least two. The [archive](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/puckering-evidence.zip) contains both checks.

## Why one extra angle can stop all bending

[Proposition 1](../../preprints/puckering/9419aa0.pdf#page=5) already proves local rigidity when the two free angles are adjacent. Here is an explicit check that goes beyond a neighbourhood for one pentagon.

Take (0,0), (2,−1), (4,0), (4,2), (0,2), numbered 1 through 5. Keep all side lengths and the angles at 1, 2 and 3. **Every realization in three dimensions is planar.**

The cosine rule fixes the three diagonals 2–5, 1–3 and 2–4. Look out from vertex 2 toward vertices 3, 4, 5 and 1, in that order. The four ray lengths are fixed. So are the three successive angles between rays, since the corresponding endpoints are joined by sides. The angle from the first to the last ray is also fixed.

In the convex starting pentagon the three angles add to the angle between the first and last rays, strictly less than a half turn. On a unit sphere this says the broken path of shortest arcs between successive directions has the same length as the single shortest arc between its endpoints. That arc is unique. All four directions lie on it, so the five points remain coplanar. Three prescribed angles can therefore defeat the four-change test even though any two are allowed by the theorem.

This observation is a written argument for the specified angle constraints. No priority claim is made.

**Next test.** Leave two nonadjacent angles free and prescribe flat bends across their vertices. Which bend patterns survive when these conditions couple the two arms? The arm calculation in Proposition 1 explicitly excludes such constraints.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
