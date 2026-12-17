# Counting outside more than one carrier

This is a written consequence of the outside-only palette hypotheses at 121 vertices. Assume a four-flat holds at most 31 old vertices. Fix a carrier $A$ and write $m$ for the number of **other** carriers. Let $T$ be the ternary residues represented by any lattice site outside $A$, and $N=|T|$. A residue occurring both on $A$ and outside it belongs to $T$. Our $N$ is the outside residue count $U$ in [the outside-only argument](OUTSIDE.md). We use

$$
  5\le m,\qquad N\le112,\qquad
  \sum_{B\ne A} p_B\le 12N-1098,
$$

where $p_B$ is the doubled price at slope $11/2$. The allowed private rows, the two palette payments and the hypotheses about exact pairs are those of the outside-only calculation. No constraint is placed here on private collisions within $A$.

## The line with one extra private site

Here is a useful improvement for the ordinary row consisting of three or more private sites on a line and one off-line site $p$. We use the old cap four on a plane, eleven pairs per center and four per boundary center, the ordinary-family interpolation result, and the parallel-chord count. Write $t$ for the number of old vertices in private binary colors. Each such vertex is the reflection of a private site in another by the midpoint rule. All therefore lie in the indicated plane.

If the line contains two old vertices, every old pair centered on it belongs to a matching. Indeed a two-edge path off the line would put three old vertices in a plane containing the line and its two old vertices. A pair meeting the line lies entirely on it. Thus at most 15 pairs are centered on the line, giving at most 26 overall. This covers the case of four or more private sites on the line, since the ordinary interpolation theorem then requires an old chord.

For three line sites write them as $-d,0,d$ after translation. The only possible old vertices off this line in the private colors are $2p$ and $2r-p$ for $r$ one of the three line sites. Indeed an extension $2p-r$ for $r=\pm d$ would have integral midpoint $p-r$ with $-r$, giving another off-line private site. The three $2r-p$ lie on a parallel line, so at most two are old vertices.

* If $2p$ is old, the middle site is either on the boundary of the carrier or interior. In the first case both outer sites lie on that boundary too, giving at most $3\cdot4+11=23$ pairs. In the second case $p$ cannot be an old midpoint. Otherwise $p=(x+y)/2$ would give $0=x+y-2p$, an integral affine expression on the old vertices of the carrier at an interior site. Thus the parallel-chord bound of 24 suffices.
* If $2p$ is absent and $t\ge3$, then either there are two old line vertices, already treated, or there is exactly one and both off-line old vertices $2r-p,2s-p$ occur. Here $r\ne s$. If $p$ is interior, neither target can be an old midpoint by the same integral-affine argument, so there are at most 22 pairs. If $p$ is a boundary site, the parallel-chord bound with an old line vertex is 20, and $p$ adds at most four.

Thus the replay may conservatively use 27 at $t=3$ and 26 at $t=4$.

## A second bound when carriers are omitted

Write $v_B$ for the lower credit on private sites of $B$ in the second palette, truncated from above at one. For any choice $D_1,\ldots,D_s$ of distinct carriers other than $A$, let $T'$ be the residues represented by a site outside the union of $A,D_1,\ldots,D_s$. Then

$$
 |T'|\ge 90-31s + \sum_{B\notin\{A,D_1,\ldots,D_s\}} v_B. \tag{1}
$$

Indeed at least $121-31(s+1)$ old vertices remain. Apply the weak second-palette proof on the original collection outside $A$ and count only identifiers represented outside all the omitted carriers. The old payment of an exterior vertex stays exterior. Each proxy lies on the open segment of the two points whose collision caused the loss, and a final replacement on a common face has carrier pattern contained in the original owner's pattern. This containment holds also for a charge through a matching exact-pattern identifier, since the losing proxy and its witness have that common pattern. Thus no replacement of an exterior payment can enter an omitted carrier. This restriction does not require a new interpolation or localization assertion for a union of many faces.

Every retained private marker of a nonomitted carrier is exterior. For a split charged to an omitted carrier, all points exterior to that carrier can be left in the same part of each identifier, so such a split does not increase the exterior count. Use the usual cost for splits charged elsewhere. The exact-pair families on two nonomitted carriers have nonnegative net second credit, and those involving an omitted carrier do not increase the exterior count by their splits. Dropping these nonnegative credits gives (1).

For reference, the row inputs are $c$ private colors, $t$ matching old vertices, $h$ private midpoint pairs, and untruncated palette lower credits $w,v$. A lower bound for the doubled price is

$$
 36c-11t+2\max(0,t-c,2t-3c)-2h+6(w+v).
$$

The [integer replay](dense_prices.py) uses the local relaxations and takes the minimum for each truncated second credit. These are lower estimates, with no assertion that every profile occurs geometrically.

| Truncated credit | −5 | −4 | −3 | −2 | −1 | 0 | 1 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Doubled price | 56 | 50 | 30 | 32 | 27 | 39 | 26 |

In particular $1098+26m\le12N$, so $5\le m\le9$ and $N\ge103$.

Let $L_s(m,N)$ be the resulting lower bound for (1). Charge 26 for each of the $s$ removed rows. For the other $m-s$ rows form the minimum total doubled price at every possible sum of credits, starting with cost zero at credit zero. At each step add one table column and take the minimum at each new credit. Retain the least credit with cost at most $12N-1098-26s$ and add $90-31s$. This gives the following [values](dense_prices.log), starting at the indicated $N$ and continuing through 112.

| $m$ | First $N$ | $L_1$ | $L_2$ |
|---|---:|---|---|
| 5 | 103 | 53,47,47,45,45,43,43,42,41,40 | 23,19,18,17,17,15,15,13,13,13 |
| 6 | 105 | 54,46,44,43,42,41,40,40 | 24,16,16,14,14,13,12,11 |
| 7 | 107 | 57,47,41,41,39,39 | 25,17,13,12,11,11 |
| 8 | 109 | 62,48,40,38 | 30,18,10,10 |
| 9 | 111 | 67,49 | 35,19 |

In particular $L_1(m,N)\ge150-N$ on this entire range.

## An affine hyperplane with many occupied residues

Let $H$ be **any** affine hyperplane of $\mathbf F_3^5$ and $a=|H\cap T|$. It has 81 positions. For any $x\in H$ at least $2a-81$ residues $y\in H\cap T$ satisfy $-x-y\in H\cap T$, by the involution $y\mapsto-x-y$.

Suppose first that some carrier $D\ne A$ lies wholly over $H$. Choose the residue $x$ of a private site of $D$. For each of these $y$, any representative of $y$ and a representative of $-x-y$ have integral mean with that private site. The mean is a nonvertex, and its carrier contains all three sites. Since the chosen site was private, **every** representative of $y$ lies in $D$. Hence

$$
 2a-81\le N-L_1(m,N). \tag{2}
$$

More generally, with any one or two private sites from distinct other carriers, the **union** of the forced sets has size at most $N-L_s(m,N)$. Overlaps must be counted only once. In particular if separate lower bounds are known on each cell of a partition of $T$, one can sum the cellwise maxima of those lower bounds.

Suppose next that no carrier other than $A$ lies wholly over $H$. For each $x\in H\cap T$, choose one exterior representative. Each of the $2a-81$ or more partners lies on a carrier through this representative by the same mean argument. The only exception to the nonvertex assertion is the constant triple of a single old vertex. Its residue is already covered once there is any nonconstant triple, which holds at all the thresholds below. All carriers used are different from $A$.

The affine residue span of a carrier has dimension at most four, by the saturated affine lattice in its rational flat. Its intersection with $H$ lies in an affine three-flat of $H$, possibly smaller. All such flats for the chosen representative contain $x$. One covers at most 27 positions, two at most 45, three at most 63. Indeed completing them to hyperplanes of $H$ through $x$, each after the first meets the first in at least nine positions. Consequently the chosen site has at least two, three or four carriers when $a\ge55,64,73$, respectively. Counting incidences of the chosen representatives, each carrier contributes at most 27 distinct residues. Thus the corresponding inequalities are

$$
 2a\le27m\ (a\ge55),\qquad
 3a\le27m\ (a\ge64),\qquad
 4a\le27m\ (a\ge73). \tag{3}
$$

The count is on distinct residues with chosen representatives, including nonvertices.

## Consequences

If $a\ge N-34$, (2) fails because $2a-81\ge2N-149>2N-150$. For $N=103$ through 106 one has $m\le6$ and $a\ge69$, contradicting the three-carrier bound of (3). For $N\ge107$ the four-carrier bound fails even at $m=9$. Thus such a hyperplane cannot occur.

This applies in particular to [full rank modulo three](ISOREFLECT.md), where $a\ge N-24$ at $N\ge103$. It also rules out the case of [rank three](RANKDROP.md) when each opposite pair of nonzero quotient classes has only one occupied orientation. Indeed all four pairs must contribute at least one class since $N>3\cdot27+4$. The four oriented classes include an affine line avoiding the origin. Its inverse image is an affine hyperplane and the discarded cells contain at most $27+4$ residues.

The [split-layer analysis](SPLIT.md) treats the remaining mixed orientations under the same outside-only pricing inputs.

From this directory in the package, replay the integer bounds with

~~~sh
set -eo pipefail
env -u PYTHONPATH python3 -B dense_prices.py | diff - dense_prices.log
~~~
