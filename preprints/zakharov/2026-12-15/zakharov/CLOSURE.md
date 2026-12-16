# How the spatial and projection proofs meet

[Result](../README.md) · [Arithmetic and geometry](README.md) · [Final Lean declarations](../lean/TetraStereo/Combinatorics/FiveStable.lean)

There are two uses of dimension three. First, a full hollow spatial image with at least nine distinct sites needs either a useful planar projection or a description in one of twelve finite models. Second, a facet with at least 19 labels in the hypothetical counterexample has at most 20 and must arise by projecting such a model. A list of tables can exclude a counterexample only after both assertions are proved.

There are two notions of hollowness in this argument. [`HollowImage`](../lean/TetraStereo/Combinatorics/WideProjection.lean) excludes ambient integer points represented by strictly positive weights on the entire projected array. [`HollowPolytope`](../lean/TetraStereo/Combinatorics/FaceVertices.lean) tests the intrinsic lattice on the smallest face of each point. The segment from 0 to 2 with only its endpoints passes the intrinsic test, since their affine lattice consists of even integers. Its midpoint 1 violates the ambient test.

## Controlling the height

A horizontal lattice site in the interior of a projection admits a representation with positive weights on every label. Look at the possible heights above that horizontal site. An integer height from such positive weights would contradict hollowness. Convexity confines all those heights to one interval between consecutive integers. Mixing with a fixed strictly positive representation gives the closed interval bound even for weights with zeros. [Wall lemma](../lean/TetraStereo/Combinatorics/GridWalls.lean)

The [horizontal dispatch](../lean/TetraStereo/Combinatorics/SpatDispatch.lean) handles a special triangle separately. In the general branch there is an **interior unimodular triangle**. Its two edge vectors are an integer basis. Subtract the integral affine height function interpolating the three lower interval endpoints. The three enclosing intervals are now all $[0,1]$. The actual heights may occupy only part of each interval. No rounding is involved. Changing the horizontal coordinates by that basis leaves five [layouts](../lean/TetraStereo/Combinatorics/SpatLayouts.lean).

At most two additional interior sites need a prescribed interval. [Each lower endpoint](../lean/TetraStereo/Combinatorics/GridExtra.lean) can be $-1$, $0$ or $1$. This leaves $1+3+9+3+9=25$ cases. The [search trees](../lean/TetraStereo/Combinatorics/GridTree.lean) split on occupancy and discard combinations whose mixtures contradict a required interval. The two outer height buckets represent entire rays. Sending those rays to a strip requires a certificate independent of height. No truncation of the spatial configuration is assumed.

The special triangle has its own [corner proof](../lean/TetraStereo/Combinatorics/SpatCorner.lean). The [combined result](../lean/TetraStereo/Combinatorics/GridSolid.lean) is `Zakharov.Slice.Spatial.Grid.solid`. It proves the covering assertion needed by the arithmetic reduction. It does not assert a unique model or a minimal list of models.

## Seven projection checks

A mass counts labels with multiplicity. A projected table has ten entries, one for each triple of nonnegative integers summing to three. The supplied list has 2,580 oriented tables of mass 19 and 24 of mass 20. Model numbers in this guide start at one. Identifiers in Lean start at zero.

| Mass | Model | How Lean obtains the table |
|---:|---:|---|
| 19 | 3 | [A single deletion](../lean/TetraStereo/Combinatorics/CubeProfile.lean) from a fixed weight vector gives 14 cases. [Four occupied sites](../lean/TetraStereo/Combinatorics/CubeProject.lean) determine the readings. |
| 19 | 8 | [588 sorted profiles](EIGHT.md) and 90 ordered row pairs. A missing center can be read by interpolation. |
| 19 | 10 | [Three coupled directions](#why-three-directions-suffice) or an affine transfer to model 8. |
| 19 | 11 | [Occupancy restrictions and a fixed frame](../lean/TetraStereo/Combinatorics/SpatEleven.lean). |
| 19 | 12 | [Line populations](../lean/TetraStereo/Combinatorics/SpatTwelveCount.lean) and [scalar projection checks](../lean/TetraStereo/Combinatorics/SpatTwelve.lean). |
| 20 | 8 | [Four sorted population profiles](TWENTY.md#the-tetrahedron). |
| 20 | 10 | [One projected pattern up to orientation](TWENTY.md#the-pyramid). |

The [final table proof](../lean/TetraStereo/Combinatorics/FiveStable.lean) proves the containment direction. It never needs the converse. A table in the list need not be attainable by any actual recurring family.

## Why three directions suffice

Consider the integer pyramid $x,y,z\ge 0$, $x+y+2z\le4$. At height $z$ the three directions are $x,y,4-x-y-2z$. Their sum is fixed. At mass 19 the bottom and middle each have at most nine labels. The tip has at most two. Hence the tip occurs and both other layers have at least eight labels.

If the bottom misses a side, permute the three directions to put the missing side at $4-x-y=0$ on the bottom. Then $x+y+z\le3$ on every occupied site. The [transfer](../lean/TetraStereo/Combinatorics/PitEscape.lean) preserves the line and plane tests, the divisibility conditions and every generated reading. This is model 8.

Otherwise the three side midpoints of the middle triangle and the tip give a common affine frame. One of these midpoints may be empty. In that case the point and line capacities force both adjacent corners and the two other midpoints to occur. Translating a parallel unit segment gives an integral value at the empty midpoint. Averaging its endpoints bounds the value between zero and three. [Frame proof](../lean/TetraStereo/Combinatorics/PitBasis.lean)

For one direction, write the level counts in increasing order.

| Height | Counts | Total |
|---|---|---|
| Ground | $a,b,c,d,t$ | $N$ |
| Middle | $e,f,g$ | $B$ |
| Tip | $h$ | $h$ |

The [extremum argument](../lean/TetraStereo/Combinatorics/PitRules.lean) forces a bottom point at level at least two and either a bottom point at level at least three or a middle point at level two. The [scalar screen](../lean/TetraStereo/Combinatorics/PitTrial.lean) leaves 34 possible rows. Requiring three nonconstant coordinates to add to three leaves just a direction, height and their complement, up to order. Thus $t=0$ in the direction read by the table.

### The constraint that removes the last spurious profiles

Write $M=b+2c+3d+4t$ for the first moment of a ground direction and $T=c+d+t$ for its population at levels at least two. Across the three directions,

$$
M_1+M_2+M_3=4N.
$$

The tail counts behave differently. Every ground site contributes once to the sum of the $T_i$, except a permutation of $(2,2,0)$, which contributes **twice**. Each of those three midpoints lies on a line through the tip and the corresponding middle midpoint. The line contains at most four labels. The total middle midpoint mass is $2B-\sum_i e_i$, since each middle corner contributes twice to the zero-level counts. Consequently

$$
\sum_i T_i\le N+12-3h-2B+\sum_i e_i.
$$

For example, take $N=9$ and $h=2$, so $B=8$. In each direction $a+e\le6$. Equality at seven would put nine labels in the plane with direction zero, where $a,e\le4$ would force $e=3$ or $4$. The height sum $e+4$ would then be seven or eight, contradicting divisibility by three. The line cap $b\le4$ gives $T\ge e-1$. Subtracting this lower bound for the other two directions from the shared upper bound gives **$T\le e+1$**.

Also $M\ge 2N-2a-b\ge2+2e$. The ground moment is divisible by three and $2\le e\le4$, so $M\ge3e$. The other two zero-level counts sum to at least $B+g-2$, by counting middle sites. Their moment lower bounds therefore give **$M\le18-3g$** in the chosen direction. When $N=8$, $h=2$, the full middle layer gives $M\le16$ and $T\le4$.

[Lean checks the identities](../lean/TetraStereo/Combinatorics/PitJoint.lean) on the three actual directions. The [arithmetic proof](../lean/TetraStereo/Combinatorics/PitRules.lean) combines them, and the [table reader](../lean/TetraStereo/Combinatorics/PitRead.lean) identifies the ten counts. An independent count of the numerical tests gives 70 normalized candidate profiles and 420 distinct oriented codes in the branch where all three sides are touched. The index includes two additional hints for profiles rejected by the moment bound. They do not count the additional cases transferred to model 8. The [full pyramid theorem](../lean/TetraStereo/Combinatorics/PitTen.lean) covers both branches.

## What is verified

The [regenerated tables](../evidence/derive-final.log) come from a separate enumeration. It finds 6,422 source populations for model 10 at mass 19. The Lean proof covers arbitrary eligible inputs by the geometric argument above. It does not assume that the enumeration found all populations.
