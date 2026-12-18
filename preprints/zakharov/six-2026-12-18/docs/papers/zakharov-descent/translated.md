# Translating a doubled triangle at each center

[Stabilization](README.md) · [Localization and binary heights](replacement.md) · [Deficit inequality](balance.md#a-deficit-inequality-with-no-localization-assumption)

**Subsequent results.** Of the four patterns left by the tests below, [three have since been excluded](README.md#three-of-the-four-population-patterns-are-impossible) even without localization. The remaining singleton case has [additional constructions](singleton.md) and a [simultaneous lifting theorem](frames.md) for certain families of arbitrary size.

**Theorem.** Under the localization hypothesis, with two free coordinates, an admissible algebraic lift has a rational hollow replacement preserving all projected sites and multiplicities if **each corner has at most three labels**. Centers may have four labels. The same conclusion holds when each center has at most two labels and the corners are unrestricted, by [the double-center theorem](balance.md). Both results can use the common table of corner heights below.

Here localization means that the sites are partitioned into corners and centers. Each center $q$ is a positive rational mean of its specified affinely independent corners, with primitive positive integer weights $b_v$ summing to $m$. Every projected comparison using several sites has mean such a $q$ and uses only that center and its specified corners. Then the center and all those corners must occur. The sets of corners can overlap arbitrarily.

We prove a more general criterion allowing four labels at both corners and centers. At corner $v$ of population $n_v$ use the following heights $A_v$ in the plane. The third column is the largest sum of the two coordinates.

| $n_v$ | $A_v$ | $d_v$ |
|---:|---|---:|
| 1 | $(0,0)$ | 0 |
| 2 | $(0,0),(1,0)$ | 1 |
| 3 | $(0,0),(1,0),(0,1)$ | 1 |
| 4 | $(0,0),(1,0),(0,1),(1,1)$ | 2 |

At each center define
$$
D=\sum_v b_v(2-d_v).
$$
This integer measures the space left in a doubled triangle after adding the corner polygons with their prescribed weights. It differs from the deficit in the preceding note. Let $r$ denote the population at this center.

**Criterion.** At every center it suffices to pass at least one of the following tests. Different centers can use different tests.

* The [binary capacity test](replacement.md#a-construction-using-one-last-coordinate) with the first coordinate of the table as the binary value.
* $D\ge 1$ and $r=1$, or $D\ge 2$ and $r\le3$, or $D\ge3$ and $r\le4$.

### Proof of the translation test

Write $\Delta=\{(x,y):x,y\ge0,\ x+y\le 1\}$. Choose nonnegative integers $a_1,a_2,a_3$ summing to $D$, with as many positive entries as possible. Put $s=(a_1,a_2)/m$. The weighted mean of all the corner polygons satisfies
$$
s+\frac1m\sum_v b_v\operatorname{conv} A_v
\subseteq\{(x,y)\in 2\Delta:x\ge a_1/m,\ y\ge a_2/m,\ 2-x-y\ge a_3/m\}.
$$
Indeed the upper bound on $x+y$ follows by summing the bounds $d_v$ in the table.

In $2\Delta$ take $r$ distinct integral points forming a hollow set $C$, with the additional requirement that the barycentric numerators corresponding to **zero** entries of $a$ be strictly positive. The three numerators are $x,y,2-x-y$.

* For $D=1$ require two positive numerators. The point with both equal to one suffices.
* For $D=2$ require one positive numerator. The three possible integral points form a unit triangle.
* For $D\ge3$ there is no additional requirement. Any subset of the unit square in the table works.

Use $C-s$ as the actual center heights. In a comparison involving this center and its corners, add $s$ to every height. The conditional corner mean and the conditional center mean belong to $2\Delta$. Between them they make **all three** numerators strictly positive. Both groups have positive mass, so the actual shifted mean is in the interior of $2\Delta$.

On the signed side the total at the corners is a multiple of $m$. Indeed affine independence forces the individual totals to be $k b_v$ for a common scalar $k$, integral by primitivity. The center heights after the shift are integral. The shifted corner contribution is integral as well, since the unshifted heights are integral and the shift contributes $km s$. Thus the shifted mean is an interior integral point of $2\Delta$. There is no such point. This rules out every mixed comparison here.

For the binary test the table uses precisely the last heights stipulated by the [binary construction](replacement.md#a-construction-using-one-last-coordinate). Only the chosen center needs to be binary in that argument, since no comparison combines two centers. Single-site comparisons fail by hollowness of each individual set. This proves the criterion. $\square$

### Proof when every corner carries at most three labels

Suppose every corner has at most three labels. Then $D\ge m\ge2$. For $m\ge3$ all center populations are covered by translation. At $m=2$ the two corners have weights one. Only $r=4$ needs checking, and a singleton corner already gives $D\ge3$.

If one corner is a triple and the other has at least two labels, select two labels there, all four at the center and all three at the triple. The selected affine dimension is at most three, since the projected sites are collinear. The integral level row $0,1,2$ has loads $2,4,3$. This contradicts [Kryeziu, Lemma 4.1, equation (16)](https://arxiv.org/pdf/2612.26343#page=15). Alternatively its sum is ten, whereas every integral reading on these nine labels has sum divisible by three. The only remaining case has two labels at each corner. Both binary levels are then singletons at both corners, giving capacity two each and four in total. This proves the theorem. $\square$

### Every localized center on a segment

Even with four-label corners, all two-corner cases can be handled in this same table. The weights must be one and one. Indeed the two corners and the center generate the lattice with positions $0,b,m$ and $\gcd(b,m)=1$. Every integral position strictly between zero and $m$ has a positive representation on all three sites and a signed one on them. Localization requires that every such position be the given center, so $m=2$.

We need only consider a full corner and $r\ge3$. A pair or more at the other corner would give the nine-label subprofile $2,3,4$, excluded by (16). Thus the other corner is a singleton. Translation works at $r=3$. For $r=4$ keep the singleton at $(0,0)$ and the full corner at the unit square. Use
$$
(1,-1),\ (-1,1),\ (1,0),\ (0,1)
$$
at the center. They form a hollow set, as the sum of coordinates splits them into two pairs on two levels. In a mixed comparison the positive mean of this sum is between zero and one, hence is an endpoint by integrality. At zero only $(0,0)$ is used on the full corner and only the first pair at the center. The signed center total is odd so the signed first coordinate is odd, impossible strictly between $-1$ and $1$. At one the full corner uses $(1,1)$ and the center uses the second pair. The positive first coordinate now lies strictly between zero and one, again impossible.

### Precisely what is left by these tests

For an admissible lift each corner and each center has at most four labels. The [deficit inequality](balance.md#a-deficit-inequality-with-no-localization-assumption) and binary test dispose of every center with $r\le2$. Indeed a singleton leaves level one empty at that corner, a pair supplies a singleton at both levels, and the triple weights are all available on level one. For $r\ge3$ the only local profiles these arguments can still leave are as follows, with **at least three distinct corners including a full corner** in each row. Every corner omitted from the middle column is full.

| Center population | Corners of size below four, counted with their weights | $D$ |
|---:|---|---:|
| 3 or 4 | One pair of weight one | 1 |
| 4 | One singleton of weight one | 2 |
| 4 | Two triples counted with repetitions | 2 |
| 4 | One pair and one triple, both of weight one | 2 |

Indeed $D=0$ is excluded. At $D=1$ a unique triple of weight one contradicts the deficit inequality. At $D=2$ two pairs counted with repetitions give binary capacity four. The preceding segment argument and $D\ge m$ when there are no full corners give the last qualification. In particular, within the localized family any failure of rational replacement would require both a four-label corner and a center carrying at least three labels on the same simplex. This is a necessary condition only.

### What deficiency one can still allow

Of these four profiles, **only the singleton row can have deficiency one**. In that case a full corner of weight one must have its four labels distributed $1,2,1$ in a normalized rational reading. This restriction on the original array is used in the [construction by shared readings](frames.md).

To see this, normalize the additional rational reading as in [the interval argument](replacement.md#two-applications-of-the-interval-argument). Every site with three or more labels spans the height plane, so its range is a positive integer. The center itself spans the plane. After translation its two reading levels are zero and one, since the open interval of possible all-positive means avoids the integers. Both levels occur and each has at most two labels. The weighted sums of corner minima and maxima are integers between zero and $m$. Their difference $W$ is the sum of the corner ranges counted with multiplicities.

Whenever a corner mean endpoint is zero or one, choose the corresponding extrema at each corner and all center labels on that level. The reading there is affine in the projection since the corners are independent and interpolate its center value. Thus there is at most one further free row. By [the one-coordinate bound](replacement.md#an-elementary-restriction-with-one-free-coordinate) the number of center labels on this level is at most the total weight of corners whose chosen extreme is a singleton. A corner with constant reading is included with all its labels.

If every corner has positive range, all ranges equal one, both endpoints are attained and the two singleton counts together are at most two except in the pair-plus-triple row. A full corner splits into two pairs, a triple contributes one and a nonconstant pair contributes two. For the pair-plus-triple row the total is three, still below four. Thus the only case to consider has a constant pair or singleton of weight one. The other corners have range at least one, so $W=m-1$ or $m$.

* If $W=m-1$, one endpoint is attained and all other corners have range one. A constant pair supplies nothing and the possible triple supplies at most one. With just a pair even a single center label on that endpoint is impossible. With a singleton or pair plus triple, the center has two labels there and the available count is at most one.
* If $W=m$, both endpoints are attained. Exactly one other corner, of weight one, has range two. It supplies at most two singletons across both endpoints. With a constant pair the total is at most two in the first profile and three in the last, insufficient. A constant singleton supplies two more. To reach four, the full corner of range two must have singleton extrema and hence two middle labels.

This proves the stated restriction. Activity rules out larger deficiency. $\square$
