# Every 123-vertex candidate has a carrier with exactly one private site

This is a written deduction from the earlier [incidence](../nextphase/note/incidence-next.md), [thirteen-carrier](../nextphase/note/eleven.md) and [equal-displacement](../nextphase/note/sharpener.md) arguments. It is independent of the rank of the exposing forms. Assume every carrier has at least two private sites. Write $M$ for the number of carriers. By the previous result, $M\ge13$. Apart from at most one exceptional carrier, each carrier has exactly two private sites.

## The case of thirteen carriers

The summed inequality (1) in the thirteen-carrier argument permits a surplus of only
$$
250(32-13)+137(32\cdot13+8(32-13)-4\cdot123)-100\cdot123=2862.
$$
For each ordinary two-site carrier the private slot surplus before paying for its doubles is at least $834,579,324$ according as $s=0,1,2$ private colors are matched by vertices. The equal-displacement bounds on doubles are $9,4,0$. Thus even after paying 51 per double the carrier leaves at least 324. The exceptional carrier, if present, pays its own expenses as in the previous argument. The pair-site terms still cancel. The minimum remaining surplus of $12\cdot324=3888$ exceeds 2862.

## Fourteen or more carriers

Reserve **all** private colors. They are disjoint between carriers. A two-site carrier reserves two. An exceptional carrier reserves two if its private sites are collinear, three otherwise.

For a remaining binary color write $n$ for its vertex count, $D$ for the total number of carrier incidences at its vertices and $e$ for its number of pair sites. For pairs of vertices in this color let $H$ count the unordered pairs with a pair site as midpoint. At each vertex count its private partners beyond the first separately for each carrier, writing $b$ for the sum on ordinary carriers and $c$ for the sum on the exceptional carrier. Define $E=2H+b+c$. We claim
$$
 6n-D+\tfrac85 e\le36+\tfrac15 E. \tag{1}
$$

If $e>0$ the pair-site analysis in the thirteen-carrier argument gives $e\le3$ and $n\le4$, enough. Otherwise take $e=0$. At a vertex of degree $d$ at most $d$ of its partners can be first private partners, and at most $3\binom d3$ can share three or more carriers, by the four-vertex triple cap. Every other partner costs this vertex a unit of $E$. Thus a degree-three, four or five vertex costs respectively at least $n-7,n-17,n-36$ units. These costs sum over vertices because $2H$ counts both ends.

* For $n\le6$ the claim is immediate. At $7\le n\le12$ all degrees are at least three. At $n=13$ the $m$ degree-three vertices give $6n-D\le26+m$ and $E\ge6m$.
* At $n\ge14$ every degree is at least four. Indeed the earlier local bound for a degree-three vertex gives at most nine single or pair contacts and three partners sharing all three carriers. Lower degrees already force $n\le6$.
* Write $r,h$ for the numbers of degree-four and degree-five vertices. Then $6n-D\le2r+h\le n+r$. Through $n=18$ this is at most 36. For $19\le n\le21$, subtracting $E/5$ leaves at most $n+3r/5\le 8\cdot21/5<36$. For $22\le n\le36$ we have $E\ge5r$.
* At $n\ge37$ use $E\ge20r+(n-36)h$. Thus $6n-D-E/5\le (41-n)h/5\le 4\cdot40/5<36$ when $37\le n\le40$, and the same expression is nonpositive thereafter.

This proves (1). Globally $\sum H\le4\sum e$ because vertices on a fixed pair of carriers number at most nine and each midpoint gives a matching. When summing over remaining colors, we must therefore charge the private colors $8/5$ for each pair site they contain. We must also charge their carriers one fifth per extra private contact occurring in the remaining colors.

* The two private colors on an ordinary carrier contain $s$ vertices with at least one incidence each and at most $2-s$ pair sites together. Their charge, including their own contribution to $6n-D$, is at most
$$
 5s+\tfrac85(2-s)+\tfrac15 b_F\le10.
$$
Here the original bounds $b_F\le16,10,0$ at $s=0,1,2$ already suffice.
* The collinear exceptional carrier has no pair sites and has $s\le2$ matching vertices. Its corresponding charge is at most $5s+c/5\le10$ by the original bounds $c\le32,10,0$.
* A noncollinear exceptional carrier has at most four matching vertices in three colors and no pair sites. Its charge is at most $20+32/5<46$. This fits the same allowance of ten plus the 36 saved on the third color.

Using $\sum D\le32M$ gives
$$
738=6\cdot123\le32M+10M+36(32-2M)=1152-30M\le732.
$$
This contradiction proves the claim.

More generally the same last estimate with $u$ one-site carriers gives $30M\le414+26u$, since a one-site carrier consumes one empty private color, leaves one additional ordinary color and pays no other charge. In particular $M=14,15,16$ requires respectively at least $1,2,3$ such carriers.
