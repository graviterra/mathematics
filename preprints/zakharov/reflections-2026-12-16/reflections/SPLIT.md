# Excluding dimension loss under the exterior inequalities

This completes the rank-three alternative of [RANKDROP](RANKDROP.md) **under the exterior pricing hypotheses**. It does not prove those hypotheses for arbitrary carriers. Let $A$ have at least six private sites spanning a real four-flat. Suppose their ternary residues $Q$ span only a three-flat $W$, translated to pass through zero. Write $T$ for the residues represented by lattice sites outside $A$, and $N=|T|$. A residue represented both on and off $A$ belongs to $T$.

## Inputs

Let $m$ be the number of carriers other than $A$. Use the [exterior bounds](DENSE.md) in the following form.

* $m\ge5$ and $12N\ge1098+26m$. By [RANKDROP](RANKDROP.md), $N\le112$. Consequently $103\le N\le112$ and $5\le m\le9$.
* For any one other carrier $B$, at least $150-N$ residues are represented outside both $A$ and $B$. Use the stronger bounds 53 at $N=103$ and 47 at $N=104$. At $N=104$, at least 19 residues are represented outside $A,B,C$ for any two distinct other carriers $B,C$. The two small values of $N$ require $m=5$.

We use the following terminology. Each carrier other than $A$ has a private representative outside $A$. Two such representatives of different carriers have different ternary residues, since trisection would otherwise force a common carrier. When $q$ is private to $B$ and $x,y\in T$ satisfy $q+x+y=0$ modulo three, **every** representative of $x$ and $y$ lies in $B$ by the integral mean argument. Call those residues forced onto $B$. The sets forced onto distinct carriers may overlap. A common forced residue is represented in their actual intersection, a rational flat of dimension at most three. Thus their overlap has size at most 27.

## A dense line in the quotient

Write $x_i$ for the size of $T$ on the coset $i$ of $W$, so the nine labels $i$ form a ternary affine plane. We have $x_0\le4$. If $x_0=4$, the four central residues contain a ternary line by the finite check below. At most **two** distinct other carriers can then have private representatives among the four. Two private representatives on the line must have the same carrier by averaging with the third residue.

Each of the four opposite pairs of nonzero labels contributes at most 27. A pair with both labels present is called split and costs at least five by [RANKDROP](RANKDROP.md). There is at most one split since $112-N\le9$. In a split pair write $b$ for the smaller count. Then $b\le11$. Write $X$ for the set of residues on that smaller side, translated into $W$. The opposite side misses a translate of $-X-Q$. The pair therefore costs at least $|X+Q|-|X|$. For $b=1,\ldots,11$ the following are lower bounds on that cost.

$$
 5,\;6,\;6,\;8,\;9,\;9,\;9,\;9,\;9,\;9,\;9.
$$

Take the larger side of the split, if any, and the occupied side of each remaining pair. These four oriented labels contain three on a line avoiding zero. Indeed choose two as coordinate vectors. The remaining two are choices of sign on $(1,1),(1,-1)$. A choice of $(-1,-1)$ completes the initial pair, and otherwise one of the initial two forms a line with the two remaining labels. The line lifts to an affine hyperplane in five-space. If $a$ is the maximum number of residues of $T$ on such a line lift, $a\ge N-4-27-b$, setting $b=0$ without a split. The largest possible $b$ below is obtained by requiring cost at most $112-N$ and $2b+\text{cost}\le27$.

| $N$ | $a$ at least, no split | Largest permitted $b$ | $a$ at least, split |
|---:|---:|---:|---:|
| 103 | 72 | 9 | 63 |
| 104 | 73 | 4 | 69 |
| 105 | 74 | 3 | 71 |
| 106 | 75 | 3 | 72 |
| 107 | 76 | 1 | 75 |
| 108 through 112 | $N-31$ | none | impossible |

[Finite checker](split_layers.py) · [Output](split_layers.log). Use the six-site lifts and kernel lines of [RANKDROP](RANKDROP.md). For each of the 75 surviving charts, the checker enumerates every central independent set of size four when the maximum is four, and tests the line claim. For each size $b$ of a nonempty smaller side, translate it to contain zero. Enumerate its remaining points in increasing order, maintaining the union of negative translates of the six private points. Prune only when this union exceeds 21, since then it cannot improve the table for any $b\le11$. Adjoining further private points only strengthens both restrictions.

~~~sh
set -eo pipefail
env -u PYTHONPATH python3 -B split_layers.py | diff - split_layers.log
~~~

## The generic exclusion

Let $H$ be the lifted hyperplane attaining $a$. Every private representative in $H$ forces at least $2a-81$ residues of $T$ onto its carrier, by intersecting $T\cap H$ with its reflection. If no such representative exists, every carrier other than $A$ meets $H$ in residues on a proper affine subspace of $H$. Indeed its rational affine hull reduces inside a ternary affine subspace of dimension at most four, and if that subspace equals $H$ then its private representative belongs to $H$.

For each occupied residue on $H$ choose one representative outside $A$. At least $2a-81$ reflected partners are present on $H$. Apart from a possible constant old triple the integral mean puts these partners on carriers incident to the chosen site. For $a\ge64$ a nonconstant partner exists, so the site has an incident carrier and the constant case, when present, is covered too. Two proper affine subspaces of $H$ through a given site cover at most $27+18=45$ residues, and three cover at most $27+18+18=63$, by extending to hyperplanes through that site. Thus $3a\le27m$ if $a\ge64$, and $4a\le27m$ if $a\ge73$, in the absence of a private representative in $H$.

For $N\ge105$ the table forces a private representative in $H$. Indeed $m\le7$ up to $N=108$, and thereafter $a\ge78$ and $m\le9$. But $a\ge N-34$, so $2a-81>2N-150$, exceeding the permitted number forced onto one carrier. The same contradiction holds at $N=103$ if $a\ge66$ since $2a-81>103-53$, and at $N=104$ if $a\ge70$ since $2a-81>104-47$.

## The two boundary rows

At $N=103$ the remaining range $a\le65$ gives $b\ge7$, costing at least nine. At $N=104$ the remaining range $a\le69$ gives $b\ge4$, costing at least eight. These costs exhaust $112-N$. Thus $x_0=4$ and the three unsplit occupied classes are full. At $N=103$ the split sides have sizes $b,18-b$ with $7\le b\le9$. At $N=104$ they have sizes 4 and 15.

The three full labels are noncollinear, since otherwise $a=81$. Name them $u,v,w=u+v$. This is always possible. In a basis of two of the labels, the third has two nonzero coordinates, and the choice $(-1,-1)$ is excluded. The two split labels are $r=u-v$ and $s=v-u$, ordered by interchanging $u,v$ so that $x_r=b$. The triples $u,w,r$ and $v,w,s$ are lines.

Within a full class at most one carrier can have a private representative. Two representatives there complete a ternary triple using a residue of the same class. Also a private representative in a full class forces all 27 residues of that class onto its carrier. On any line of three distinct labels $i,j,k$, a private representative in class $i$ forces at least $\max(0,x_j+x_k-27)$ residues in each of $j,k$ onto its carrier.

**At 103**, a private representative in $r$ or $s$ forces two full classes, hence 54 residues. One in $w$ forces $27+2(18)=63$. Both exceed 50. Only $u,v$ remain outside the central class. This gives at most $2+1+1=4$ other carriers, contradicting $m=5$.

**At 104**, a representative in $w$ forces $27+2(19)=65>57$, impossible. The two classes $u,r$ together can supply at most one carrier. A private representative in $r$ forces all of $u$ and $w$ onto its carrier, excluding another carrier with a private representative in $u$. Two different carriers with private representatives in $r$ would overlap on 54 residues. The classes $v,s$ together likewise supply at most one carrier. A private representative in $v$ forces $27+2(15)=57$ residues, and one in $s$ forces 54 on $v,w$ plus $2(15)-27=3$ on $s$. Two distinct carriers would force at least $57+57-27=87$ residues onto their union. The two-carrier exterior bound permits at most $104-19=85$. Including at most two central carriers again contradicts $m=5$.

This excludes every split and unsplit case subject to the stated pricing inputs.
