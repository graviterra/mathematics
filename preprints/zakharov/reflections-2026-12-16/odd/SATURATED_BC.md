# The rigid and one-parameter lifts admit no rational extension

**Theorem.** Every member of families B and C is inclusion-maximal as a unit configuration in rational five-space. No restriction on the projection or height of the proposed extra point is needed. This is a written proof with a small [integer calculation](check_saturated.py). It does not require either large population enumeration.

Use the [coordinates](witnesses.json) in the [height classification](SPACES.md). Write a point as $(x,y,z,t,h)$. In C allow any positive rational gap $g$ over the positive first axis, so the heights there are $(3-g)/2,(3+g)/2$. All other data are fixed. In B all data are fixed. Rational affine changes preserve the claim. Call the first four coordinates the projection.

Suppose a distinct new point $q=(b,H)$ can be adjoined, and let $K$ be the old convex hull. The signed affine lattice consists of integer combinations of the enlarged list with coefficients summing to one. Two obstructions will be used.

* Every label must be an extreme point. A convex expression using other labels would give a forbidden average on adding positive weight at the label itself.
* No signed affine lattice point can lie in the interior of the enlarged hull. Indeed one can subtract a small positive multiple of the uniform mean there, rescale to stay in the hull, then restore the uniform contribution to give strictly positive weights everywhere. All data are rational, so the weights can be chosen rationally, for instance by using simplices for convex expressions.

## 1. The projection is forced to be integral of odd sum

The old difference lattice contains $(D_4,0)$ and the vertical unit vector, where $D_4$ consists of integer four-vectors with even coordinate sum. The positive third axis has a vertical pair of gap one. All signed axes except possibly the positive first have integer heights. Their projected differences generate $D_4$, since one has the differences between coordinate axes and twice a coordinate axis. Thus the old signed affine lattice contains every point with odd-sum integral projection and integral height.

For each signed axis $d$, the projection of $K$ contains a relative neighborhood of $d$ in the hyperplane $d\cdot v=1$. Indeed the differences from $d$ to projected sites paired across $d$ span three dimensions. Over each axis except the positive first there is a vertical interval of length at least one in $K$, with integer endpoints. In the last coordinate direction this uses midpoints of opposite projected pairs. On both second axes and the negative first the interval has length at least two. In B it has length three on the positive first.

The sixteen corners of $[-1/2,1/2]^4$ are interior projected points. Each is the midpoint of a signed axis and an occupied triple. A supporting form there would also support at the axis, so by the neighborhood property would be normal to its coordinate hyperplane, impossible at a half-coordinate. The height intervals at these corners have lengths at least $3/2$ for negative first coordinate and at least one for positive first coordinate. Taking midpoints of pairs of labels suffices for both bounds, even omitting the two variable labels of C. These elementary checks are in `check_base`.

Translate $b$ by a nearest vector of $D_4$, obtaining $v$. Comparing with the other translates by $\pm e_i\pm e_j$ shows $|v_i|+|v_j|\le1$ for every pair. We can assume $v_1\le0$ since reflecting the translated lift through an old integer label and then subtracting twice that label negates the lift within the enlarged signed affine lattice.

If $v$ is not a signed axis then $m=\max_i|v_i|<1$. When $m\le1/2$ put $w=v$. Otherwise write

$$
v=(2m-1)d+2(1-m)w
$$

with $d$ the maximizing signed axis. The pair inequalities put $w$ in the half-cube and $w_1\le0$. In either case $w$ is an interior projected point. Any convex decomposition into half-cube corners uses at least half its weight at negative first coordinate. The interval over $w$ thus has length at least $5/4$. By convexity $v$ is also interior with interval length strictly greater than one. The vertical unit step now gives a lattice lift strictly inside that interval, hence interior in $K$. This is impossible. It follows that $b$ is integral of odd sum.

## 2. No extra point over the ternary cube

Over a signed axis $d$ carrying two heights $a<c$, an opposite projected pair $d\pm r$ with $r\ne0$ must have heights summing to $a+c$. Indeed its mean height must lie strictly between $a$ and $c$ or an axis label ceases to be extreme. If the sum $s$ differs from $a+c$, one of $s-a,s-c$ lies strictly between the two heights. This is an integer affine combination of the two off-axis labels minus one axis label. It admits a positive rational average over all four labels by giving a small positive weight to the pair mean and interpolating on the axis. That violates the unit test.

A third point over a doubled axis is impossible. Each of the two single axes of the last coordinate has old opposite pairs with two different sums, so cannot double. Over every triple the doubled axes force a unique height by the preceding rule. At occupied triples it is the one already present. At each of the four holes, the forced point would create an opposite pair in a last-coordinate link with mean strictly on the other side of its sole axis label from an existing pair. That label would cease to be extreme. The calculation `check_inside` uses only the sums at doubled axes, unchanged throughout C.

## 3. Escaping the cube forces integer heights

Suppose $d\cdot b>1$ for a signed axis $d$. Any strict interior point of the vertical interval over $d$ becomes interior in the enlarged hull. A supporting form there would have zero vertical coefficient and therefore be normal to the projected face, which the new point crosses.

Consequently no such interval can exceed one in length. In particular $|y|\le1$, $x\ge-1$, and $x\le1$ for B, where here and below $b=(x,y,z,t)$. If C exits the positive first face, the gap $g$ cannot exceed one. Over every odd integral projection the enlarged lattice admits vertical shifts by any element of the additive group generated by $1,H$ and, in C, $(3-g)/2$. Indeed each of those heights can be compared with a lift at integral height over its own projection. Write the positive step of this group as $1/D$.

An exit through any interval of length one forces $D=1$. In this case $H$ is integral and in C the gap is an odd positive integer. The hull then contains the displayed $g=1$ model.

The only alternative is C with $g<1$ and just the positive first face crossed. Since the two endpoints over that axis are lattice points, the gap must be the step $1/D$. Now $(3D-1)/2$ is integral, so $D$ is odd and $g\le1/3$. Use the affine height
$$
F=2h-3+y+2z+5t.
$$
At the positive first axis the two values are $\pm g$. At each signed second axis both $\pm2$ occur. At the four projected sites $(1,0,\pm1,\pm1)$ the value is zero. Give $q$ weight one and distribute weight $x-1$ between the signed second axes, cancelling $y$ and choosing $F$ of magnitude two with the same sign as $F(q)$, either sign at zero. Use weight one on the four last sites to cancel $z,t$. The mean projects onto the positive first axis, with
$$
|F|\ge 2(x-1)/(x+1)\ge 2/3>g.
$$
One of the two old axis labels ceases to be extreme, a contradiction.

## 4. The remaining exterior test

It suffices to use B and the displayed C with unit gap. When $g>1$ is odd, the positive first face cannot be crossed. At every other possible exit the old axis labels used below are unchanged and the displayed hull lies in the actual hull.

For each remaining possible exit $d$, take the two integer heights $l,u=l+1$ given by the minimum and maximum of means of pairs over $d$, allowing repetitions. At least one endpoint is an actual label. At either endpoint $p$ consider the cone of supporting normals
$$
a\cdot(v-p)\le0
$$
over all displayed old points $v$. To avoid the interior obstruction some nonzero supporting form must still exist after adding $q$. If $p$ is an actual label, a form strictly separating it from $q$ is necessary since it must remain extreme. It suffices to test extreme rays, as a nonzero nonnegative combination cannot weaken all its summands. The purely projected ray $(d,0)$ fails because $d\cdot b>1$.

The calculation `rays` uses integer arithmetic. Five independent inequalities give an initial simplicial cone whose rays are signed minors. On intersecting with each further half-space, retain the feasible rays and include intersections from every pair on strictly opposite sides. These generate the intersection by pairing positive and negative contributions in any conical combination, leaving feasible terms. A feasible nonzero ray is extreme precisely when its active rows have rank four. Otherwise a small perturbation in the common nullspace splits the ray into nonparallel feasible rays. This criterion remains valid for a cone of lower dimension. Independence of the initial rows ensures pointedness.

Scale each nonprojected ray to vertical coefficient $-2$ for the lower endpoint or $2$ for the upper, possible with integral entries here. The resulting affine inequalities have the form
$$
A\cdot b+c-2\delta H\le0
$$
where $\delta=1$ at the lower end and $-1$ at the upper. Require strict inequality at each actual label. At least one cut per endpoint must hold. Thus among sums of one lower and one upper cut at a crossed face, some sum must be strictly negative.

Here is how the finite search is bounded. Write $W=\max(|z|,|t|)$ and the coefficients of a summed cut as $(X,Y,Z,T,C)$ so its value is $Xx+Yy+Zz+Tt+C$. The calculation `check_bounds` verifies the following inequalities on every pair of cuts.

* For the positive first face in C, $X\ge|Z|+|T|$ and $2X\ge |Y|-C$. This excludes $x\ge W+2$, so $x\le W+1$ in both families.
* At a signed third or fourth axis $d$, put $s=2d\cdot(X,Y,Z,T)-|Z|-|T|$, adding $\min(X,0)$ to $s$ for C. Then $s\ge0$ and $4s\ge|X|+|Y|-C$. If $W\ge4$, choose the signed maximizing axis. Every summed cut there is at least $Ws-|X|-|Y|+C\ge0$, impossible.

Thus $W\le3$. The final check tests every remaining exterior odd-sum projection and every permissible integer height using the separate endpoint inequalities. In B none of 180 projections permits a height. In C only eight points survive across 348 projections. Each puts an unchanged old label exactly halfway between itself and another unchanged old label. For instance $(-1,-1,-1,-2,7)$ and $(1,-1,-1,0,3)$ have midpoint $(0,-1,-1,-1,5)$. This finishes the proof.

## Replay

Run with Python 3.10 or later and assertions enabled. Only the standard library and the supplied coordinates are required.

~~~bash
set -o pipefail
python3 -B check_saturated.py | diff - check_saturated.log
~~~

[Expected output](check_saturated.log)
