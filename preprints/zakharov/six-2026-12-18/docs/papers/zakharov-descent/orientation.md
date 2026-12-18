# Shared parallelograms and rationalizing the readings first

[Descent](README.md) · [Translated triangles](translated.md) · [Full centers](global.md) · [Even denominators](singleton.md)

## A three-color construction

Use the [localized setting](replacement.md#the-projected-geometry). Consider a four-label center with a singleton corner of weight one and all other corners full. Choose **one color per full corner**, from $1,2,3$. Count colors with the corner weights separately at each center. If some color occurs exactly once at each such center, these centers can all be lifted rationally. A monochromatic set at an even denominator is allowed as well.

For three corners of weights one, one, one with a single singleton, join the two full corners by an edge. A proper three-coloring suffices.

### Construction at the corners

Use barycentric height triples, retaining only the first two coordinates as the new rows. With $e_i$ denoting the coordinate vectors, use
$$
P_i=\{2e_i,\ e_i+e_j,\ e_i+e_k,\ e_j+e_k\},
\qquad \{i,j,k\}=\{1,2,3\},
$$
at a full corner of color $i$. This is a parallelogram. A singleton uses the zero vector. Also allow triples with heights $e_1,e_2,e_3$ and pairs with any two of these, chosen once per pair. At each corner the sum of coordinates is the number $d_v$ from [the translated table](translated.md). The third entry is recovered locally by interpolating $d_v$ affinely on the simplex and subtracting the first two entries. Thus any two entries can serve as readings on the simplex and receive arbitrary values at the center by inverting this change of coordinates.

Suppose color $i$ occurs with total weight one. Use $x_i$ as the first local reading, and $x_j$ as the second, for some $j\ne i$. On the special corner of color $i$ the first reading has counts $1,2,1$ on $0,1,2$. Each other full corner has two labels at each of zero and one, with second coordinates a unit apart on either level. The singleton reads zero. The weighted sum of minima of the first reading is zero, and the weighted sum of maxima is $2+(m-2)=m$.

Give the center two labels on each level $l=0,1$ of this reading. A mixed comparison gives an integer first reading in the interval $[0,1]$. Thus both conditional means equal that endpoint. Only the corresponding extremal labels can occur at each corner. Let $B_l$ be the weighted sum of the minima of the second coordinate on these selected groups. Their possible conditional means fill
$$
[B_l/m,(B_l+m-2)/m].
$$
On level $l$ give the center second coordinates $(B_l-1)/m$ and $(B_l-1)/m+1$. After subtracting the first of these values, the conditional corner mean is strictly between zero and one. Every signed mean is integral after this subtraction since the total signed corner mass is a multiple of $m$. The center alone is hollow by its two layers. Every change of coordinates was local to the verification. The corner heights themselves agree on all overlaps.

If all full corners here have the same color and $m$ is even, the [even construction](singleton.md#all-even-denominators) applies. Send the repeated parallelogram to the unit square, then use an affine correction sending the singleton to zero while leaving the other corners unchanged. Pull the center heights back through these maps.


### Combining the construction with other profiles

The [translated triangle test](translated.md#proof-of-the-translation-test) depends only on containment of each corner set in $d_v\Delta$ and integrality. It works without alteration for all three parallelograms. To use the binary test at another center it suffices that a coordinate $i$ be absent among the full colors there and belong to the two choices of **every** pair there. Then $x_i$ is binary. On each level, whenever a corner has two points they have second coordinates a unit apart. A single point need not have value zero. If that level has no absent corner, put $B$ equal to the weighted sum of its minimum second coordinates, then subtract $B/m$ in the comparison. The signed integrality and interval proof works with the adjusted center heights. If a corner is absent, that level has no mixed test. In particular two colors for full sites and pairs all using the remaining coordinate preserve the binary test everywhere.

## Rationalizing the covectors instead of the heights

Suppose every multi-site comparison is localized at a center with three corners of equal weight, one singleton and two full corners, and four labels at the center. At each center suppose a nonzero linear form over $K=\overline{\mathbb Q}$ on the original two height coordinates has these values up to translations at the corners.

* On one full corner its values are $0,1,1,2$.
* On the other its values are $0,0,1,1$.

The roles can vary between centers. Then there is a rational hollow lift, without a coloring assumption. This covers in particular the case when each restriction has deficiency one by the [endpoint argument](translated.md#what-deficiency-one-can-still-allow).

**Proof.** Each form evaluates integrally on differences at its incident full corners. At each corner choose a maximal linearly independent set of incident forms over $K$. Every other incident form is a rational combination of them. For two independent forms this follows by evaluating on two independent differences, available by noncollinearity. For one form use a difference where it is nonzero.

Map the finite rational span of all the chosen forms to $(\mathbb Q^2)^*$ by a single rational linear map. Require every local basis to stay independent. These are finitely many polynomial nonvanishings in the images of a rational basis of the span. They are possible over $K$ by the identity inclusion, hence over $\mathbb Q$ by infinitude. This preserves all rational expressions above, even around cycles.


At a corner with two independent forms, solve for the new rational differences from their prescribed evaluations in the new basis. This produces exactly the same shape up to an invertible transformation over $K$, so the corner is hollow. All its required readings have the right differences. With one independent form one can choose a square in a rational frame so the form is a coordinate for $0,0,1,1$ or a sum of coordinates for $0,1,1,2$. Permuting the four labels realizes the required readings too. Translate all reference labels to zero. Singletons have no differences to prescribe. Sites outside the tests may be filled independently by subsets of the unit square.

At each center independently normalize the first reading by an interpolated correction and choose a complementary rational second reading. In each of the two extremal tests there is **only one** doubled corner group, at the ordinary corner. Its second-coordinate gap is nonzero. Normalize this gap to one separately on the two levels for purposes of the interval proof. Within a given test this is just rescaling the second coordinate by a nonzero rational number, allowed because the first reading has already forced the corresponding extrema. Assign the two center labels there by the same interval formula and undo the rescaling. The prescriptions on the two levels are independent. This completes the construction. $\square$

A larger denominator can require equal gap ratios across multiple ordinary full corners. Preserving the linear identities of the covectors alone does not give that conclusion.
