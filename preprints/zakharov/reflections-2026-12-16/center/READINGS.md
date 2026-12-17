# A forty-third point would constrain every coordinate system

A ternary reading is an affine function taking values in {−1,0,1} on the selected labels. Count nonconstant readings up to overall sign. Assume a rational unit configuration X has at least 43 labels and five ternary readings with independent linear parts in dimension five. Use these as coordinates.

**Conclusions.** The linear parts of all ternary readings together form a totally unimodular matrix. There are at most **15** nonconstant readings up to sign by the classical bound for such matrices. Using the geometric constraints and [two finite checks](directions.py) gives at most **12**. These are necessary conditions. They do not establish existence at 43.

## A change of basis has no room to stretch the lattice

The [full-lattice theorem](FULL.md) gives ℤ⁵ as the integer affine lattice of X. Each reading is integral on X and hence on ℤ⁵. Its linear part and constant are therefore integral. Every nonconstant reading uses all three values, since two parallel four-flats hold at most 40 labels by Section 1 of that theorem. In particular the linear part determines the constant.

Take any five independent readings. Their joint image is another ternary representation, so its integer affine lattice is again ℤ⁵. The affine map carries the original integer affine lattice onto that of the image. Its linear part must have determinant ±1. Any square minor can be completed to a five-row determinant by adjoining the standard coordinate readings on the unused columns. Consequently every square minor is 0 or ±1. This reasoning also works in any basis of five independent readings.

## Counting directions

Here is a proof of the general bound in the form needed here. Consider distinct nonzero rows up to sign of a totally unimodular matrix of rank r with r columns, including the coordinate rows. Choose one row e as the first coordinate by completing it to a row basis. In the new basis total unimodularity still holds by completing minors to full determinants as above. Delete the first column and remove duplicates up to sign. Only e disappears as a zero row. Align the signs of rows with the same nonzero projection.

Each projected row has at most two lifts. The first entries differ by at most one, by the two-row minor with any nonzero projected entry. Call a projection with two lifts doubled. In a minimal dependence of k projected rows, at most two rows can be doubled. Indeed choose k−1 projected columns of rank k−1 on these rows. The k signed maximal minors are all ±1, since they give a nonzero dependence and none of its coefficients can vanish. Restore the first column and choose lifts independently. Expanding this determinant down the first column shows that its range has width equal to the number of doubled rows. That width is at most two.

The doubled projections are thus independent, since the simplified projections have no dependence on one or two rows. There are at most r−1 of them. If N(r) denotes the maximum, then N(0)=0 and

    N(r) ≤ 1 + N(r−1) + (r−1) ≤ r(r+1)/2.

In particular N(5) ≤15. This part requires no hypothesis on midpoint fibers.

## Thirteen rows would force four doubles

Suppose there are at least thirteen readings up to sign. Select exactly thirteen, including the five coordinates. Some row must have four doubled projections when used as the first coordinate. Here is a finite proof.

Reduce the rows modulo two. Total unimodularity makes the rank of every subset unchanged, since every nonzero minor is ±1. In particular we have thirteen different nonzero binary rows, five of which are the standard basis. These leave only 26 choose 8 possibilities.

If no row has four doubles, then the number of distinct nonzero classes modulo each row is between nine and ten. Indeed it equals twelve minus the number of doubles and is at most N(4). Modulo any two distinct rows, the number is at most N(3) = 6. These are the same projected counts in the binary and rational settings, since membership in the span of the selected rows and equality up to proportionality after projection are rank tests. In the rational projection these are precisely zero and equality up to sign, as is seen by extending the chosen rows to a basis and contracting their columns.

The [first check](directions.py) uses bitwise exclusive-or for addition in the binary vector space. It takes the smallest integer in each two- or four-element coset as its identifier. All [1,562,275 lists](directions.log) fail at least one of the tests. Thus four doubles occur.

## The graph of differences

First consider the situation of r−1 doubled projections in rank r. Use them as a projected basis and choose lifts called uᵢ, so their mates are uᵢ−e. Every other projected row uses exactly two basis directions. It uses at least two since it is new, and at most two by the minimal dependence argument. Its nonzero coefficients are ±1 by the basis property.

Orienting the projected basis directions suitably, all these rows can be taken to be differences. To see this, represent each extra projected row up to sign by an edge ij of the form uᵢ−sᵢⱼuⱼ with sᵢⱼ = ±1 in projected coordinates. There cannot be two edges of opposite signs on the same pair by a minor of magnitude two. The product of the signs on every cycle is one, since the determinant on a consistently directed cycle is, up to sign, one minus that product. Choose signs along a spanning forest to make every edge a difference. When reversing a basis direction use e−uᵢ and −uᵢ as its two lifts.

The actual lift of a difference is uᵢ−uⱼ. In fact if it were uᵢ−uⱼ+c e, expanding in bases obtained by switching either or both of the lifts of uᵢ and uⱼ would require c and c±1 all to be in {−1,0,1}. Hence c=0.

The thirteen selected readings therefore have linear parts represented by edges among six vertices 0, e, u₁, u₂, u₃, u₄. They include all five edges from zero, all four from e to the uᵢ and four of the six edges between the uᵢ. Exactly two edges are missing. Orient each reading by the direction of its edge, negating the reading when reversing the direction.

## Why the constants and the signs matter

Around a triangle the three readings sum to an integer constant. If nonzero make it positive by reversing the cycle. It is at most one, since one of the readings attains −1. If it equals one, subtract the three readings from one. This gives three nonnegative integer entries summing to two, so we have a projection to the doubled triangle. Each side holds at most 20 by the four-dimensional ternary bound. Each midpoint holds at most nine since its fiber has dimension three. Adding the three side counts and three midpoint counts gives twice the total population. To reach 86, at least two distinct midpoints must each have nine labels.

There is a fourth vertex adjacent to all three vertices of this triangle, since among the three remaining vertices at most two can be obstructed by missing edges. Orient its three incident readings outward to the triangle. On a fixed midpoint their pairwise differences are constant, being the corresponding triangle readings up to sign and an additive constant. Moreover each incident reading takes all three values on the nine labels. Its linear part is independent of the two triangle directions, so each value holds at most four labels by the plane cap. Consequently all three incident readings coincide on that midpoint, since two translates of the full ternary range can be equal only with zero offset. This holds on both nine-point midpoints. The pairwise differences are zero on both, which forces identical triangle readings there, a contradiction.

Every triangle relation thus has zero constant. In particular each listed difference is the actual difference of the affine coordinate readings, by using the triangle with the zero vertex. Two coordinates whose difference is listed cannot take opposite nonzero signs.

## Counting opposite pairs

The two missing edges are adjacent or disjoint. Enumerate all allowed nonzero ternary coordinate vectors by the preceding sign restriction. Up to overall sign these give 34 or 33 directions respectively. Write a direction as the pair {a,−a}. If the origin is present, no pair can be fully occupied because its midpoint is the origin. This permits at most 35 labels. Otherwise call a direction active when at least one of its labels is present. To reach 43 we need at least 43 minus the number of active directions to have both labels present.

All such fully occupied pairs are on the boundary of the same closed halfspace through zero by the [lattice theorem](FULL.md) in this basis. There are at most ten, since that hyperplane has capacity 20. Thus at most one direction can be absent.

Suppose both signs are present on two distinct directions a and b. Neither a+b nor a−b can have an active direction. Otherwise choose the signs so z=a+b is a label. Then a+b−z is an integral expression for zero of mass one. A positive combination of all five labels with the same average results from the zero sum z+(−a)+(−b) together with both opposite pairs. This violates the unit condition.

The [second check](directions.py) tests every allowable choice of absent direction, including none. From the active directions it chooses the required number of fully occupied pairs in increasing order, excluding those incompatible by the preceding sum test and requiring span of dimension at most four. All [36 cases](directions.log) fail. Thus thirteen readings would contradict the size of X.

~~~bash
set -eo pipefail
python3 -B directions.py | diff - directions.log
~~~
