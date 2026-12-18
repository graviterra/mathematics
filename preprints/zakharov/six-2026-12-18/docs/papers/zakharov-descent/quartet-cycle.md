# Matching the secondary readings on four supports

[Descent](README.md) · [Binary readings](fibers.md) · [The test on shared sites](cliques.md#a-linear-test-when-the-shared-sites-are-dependent)

We give written results for [admissible arrays](README.md#what-must-be-proved) with a rational projection $x$ and two remaining coordinates $y\in K^2$ over a characteristic-zero field. A site is a distinct value of $x$. We assume at least three labels at every site under discussion.

* For an irrational quartet, three independent vectors obtained from the original readings suffice to match the new readings, even with affine dependencies among the shared sites. Failure of this independence requires two explicit equalities among four rational parameters.
* In projection dimension four, suppose the sites lie in the integral simplex $4\Delta_4$ and its five facet lists are active and meet pairwise. Then either there is a rational hollow lift or there are at most 86 labels. This result also covers a repeated direction. For an [irrational quartet](#removing-all-conditions-on-the-fifth-facet) the fifth facet needs no hypotheses and the total is at most $L(6)$.
* An [exceptional quartet](#an-exceptional-quartet-that-requires-changing-the-tables) in higher dimension rules out reusing the local tables even with arbitrary changes of directions, independent secondary rescalings, affine corrections and permutations at each site. It has a rational lift with different tables.

## A quartet with dependent shared sites

Suppose there are exactly four maximal active supports $S_i$. Assume they meet pairwise, have deficiency one, and have four distinct directions with irrational cross-ratio. By the [four-cycle condition](fibers.md#the-four-cycle-condition) we may number the supports so the two determinant classes are

$$
0:\ 13,14,23 \qquad 1:\ 12,24,34 .
$$

At each $i$ choose the binary reading $r_i=\ell_i y+f_i(x)$ supplied by the [binary argument](fibers.md#the-binary-reading). Flip it if necessary so the doubled level at an intersection of class $k$ is $k$. Every shared site has three labels, and no site belongs to three supports. The three pairs $(r_i,r_j)$ at an intersection of class $k$ are all binary pairs except $(1-k,1-k)$. Write $\Delta_{ij}=\det(\ell_i,\ell_j)$ with these signs.

Define nonzero rationals

$$
b=\frac{\Delta_{13}}{\Delta_{23}},\qquad
d=\frac{\Delta_{12}}{\Delta_{24}},\qquad
c=\frac{b\Delta_{12}}{d\Delta_{34}},\qquad
u=\frac{d\Delta_{14}}{c\Delta_{13}} .
$$

**Theorem.** A rational hollow lift with the same projection and two remaining coordinates exists if at most one of the following four numbers vanishes.

$$
A=1+b,\qquad B=b+c,\qquad C=cu+d,\qquad D=d-1 .
$$

### A common choice of coordinates

Put $t=b\Delta_{12}/(c\Delta_{13})$. It is irrational since the two classes differ. Substitution into the Plücker identity gives $t^2-t+u=0$. Use the unique change of height coordinates taking the first two rows to the first two entries below. The ratios of determinants then give the other two.

$$
\ell_1=(1,0),\quad \ell_2=(0,t/b),\quad
\ell_3=(-1/t,1)/c,\quad \ell_4=(-1,u)/d .
$$

From now on take determinants in these coordinates. Put $D_0=1,D_1=t$. Thus $\Delta_{ij}/D_k$ is nonzero rational for each edge of class $k$.

Choose $m_i$ with $\det(\ell_i,m_i)=1$. On each level $a=0,1$ of $r_i$ we can use a rational secondary reading

$$
h_{ia}=D_a m_i y+g_{ia}(x)
$$

such that the level is rational hollow with $x,h_{ia}$. Indeed each level covers all the sites of $S_i$ and includes a double at an intersection of its own class. It is active over $x$ and has exactly one remaining height dimension. A rational row independent of $x$ exists by admissibility. Its determinant with $\ell_i$ is a rational multiple of $D_a$ by the gap computation in [the cycle construction](cliques.md#replacing-the-levels-around-cycles). Rescale by a rational number and absorb a multiple of $r_i$ into the affine term on that level. The terms $f_i,g_{ia}$ may have coefficients in $K$.

### Removing the site dependence of the shared values

For each ordered pair write

$$
\ell_j=\Delta_{ij}(m_i+\alpha_{ij}\ell_i).
$$

At a shared site on edge $ij$ of class $k$, take the two labels with $(r_i,r_j)=(0,k),(1,k)$, one on each level. Evaluate $h_{i0},h_{i1}$ on these respective labels. Subtraction gives

$$
h_{i0}-h_{i1}/t=\alpha_{ij}+g_{i0}(x)-g_{i1}(x)/t .
$$

In fact $\ell_j$ has difference zero on the two labels and $\ell_i$ has difference $-1$ in the indicated order. Let $p,q:K\to\mathbb Q$ be rational linear maps extracting the coefficients of $1,1/t$ on their rational span, extended linearly to $K$. Write $G_i=g_{i0}-g_{i1}/t$. Subtract $p(G_i)$ from $h_{i0}$ and add $q(G_i)$ to $h_{i1}$, changing the affine terms accordingly. These are rational affine corrections because $x$ is rational. The two selected values now equal

$$
p(\alpha_{ij}),\qquad -q(\alpha_{ij}).
$$

Use the same notation $h,g$ after the change. On the doubled level the other label changes the secondary value by $(1-2k)D_k/\Delta_{ij}$. In particular the mean $s_{ia,j}$ of the secondary values at a shared site on level $a$ depends only on the ordered edge and the level. The unordered gap agrees from the two sides.

### Affine differences supplied by the original array

Define a $K^2$-valued affine function $W_i$ on each support by the two equations

$$
\ell_i W_i=f_i,\qquad m_i W_i=g_{i0}.
$$

For the label with $(r_i,r_j)=(0,k)$ we have $\ell_i(y+W_i)=0$ and $m_i(y+W_i)=p(\alpha_{ij})$. Since $\ell_j(y+W_j)=k$, this implies

$$
\ell_j(W_j-W_i)=k-\Delta_{ij}p(\alpha_{ij}).
$$

The reversed calculation gives the value under $\ell_i$ as well, possibly using a different label at the same site. Thus $W_j(x)-W_i(x)$ is a **constant vector** $V_{ij}$ on the entire overlap. The two equations determine it uniquely.

For an explicit calculation take $m_1=(0,1)$, $m_2=(-b/t,0)$, $m_3=(0,-ct)$ and $m_4=(0,-d)$. Using $\alpha_{ij}=\det(\ell_j,m_i)/\Delta_{ij}$ and $t=1-u/t$ gives

$$
\begin{array}{c|cc}
ij & (V_{ij})_1 & (V_{ij})_2\\ \hline
12&-1&b/t\\
13&-c&-c/t\\
14&-d&(1-d)/u\\
23&0&0\\
24&-b-d&-b/t\\
34&c-d-(cu+d)/t&-d/(ut)
\end{array}
$$

Take the three sums $V_{1i}+V_{ij}-V_{1j}$ for $ij=23,24,34$. In the basis $1,1/t$ on each coordinate their rows are

$$
\begin{pmatrix}
B-A&0&0&B\\
-A&0&D/u&0\\
0&-C&D/u&-C/u
\end{pmatrix}.
$$

They have rank three exactly when at most one of $A,B,C,D$ vanishes. If $C\ne0$ the last row is independent of the first two, whose nonzero candidate minors are $AB,(B-A)D/u,-BD/u$. If $C=0$ the only candidate minor of size three is nonzero exactly when $ABD\ne0$.

### Matching the means

Under the rank hypothesis, **any** antisymmetric rational edge values $z_{ij}$ can be written on all shared sites as $a_j(x)-a_i(x)$ for rational affine functions $a_i$. Indeed choose a rational linear functional $L$ on $K^2$ carrying the three independent vector sums to $z_{1i}+z_{ij}-z_{1j}$. Then $z_{ij}-L(V_{ij})$ has zero sum on each of these triangles. It is $b_j-b_i$ for constants $b_1=0$ and $b_j=z_{1j}-L(V_{1j})$. Take $a_i=L(W_i)+b_i$.

For each level $a$ separately apply this assertion with $z_{ij}=s_{ia,j}-s_{ja,i}$ and add the resulting function to each secondary reading. The corrected means agree, so the unordered secondary values agree since the gaps already match. At each shared site permute the labels separately in the local descriptions to give the same pairs of binary and secondary values. This is permitted because only the site and population are prescribed. Keep the local values at private sites. Assign arbitrary rational values to any labels outside the four supports.

Any forbidden comparison for this rational lift would be active over $x$ and hence contained in some $S_i$. The binary coordinate forces a single level. There the corrected secondary reading gives a hollow array, a contradiction. This proves the theorem. The rank condition concerns this construction only. When two or more parameters vanish, the [affine matching equations](cliques.md#a-linear-test-when-the-shared-sites-are-dependent) may still be solvable.

## The integral simplex in projection dimension four

Suppose all projected sites are nonnegative integer vectors of length five with coordinate sum four, with at least three labels per occupied site. Suppose each list $S_i$ of all labels with $x_i=0$ is active and the five lists meet pairwise.

**Theorem.** Either there is a rational hollow lift with the same projection and two heights or the total population is at most 86. If the five lists have deficiency one and five distinct directions which cannot simultaneously be made rational, the population is at most 75.

A signed integral mean which is also a positive average is a nonnegative integer point with coordinate sum four. It has a zero coordinate, and the entire positive support lies on the corresponding facet. Hence the five lists cover all active supports. If some of them are properly contained in others, take the inclusion-maximal ones. Each active list has deficiency zero or one.

If one of the five lists has deficiency zero, choose two independent rational rows there beyond the projection. They exist because three labels at a site have independent height differences. Use their height coefficients as a common coordinate frame. In this frame the height differences within each site of that list are rational. Every deficiency-one list meets it at such a site, so its rational reading has rational height coefficients in this frame, by evaluating on two independent differences. This gives a rational lift by the [rank argument](README.md#convert-the-local-conditions-to-dimensions-of-images). The same argument works whenever the directions can simultaneously be made rational. Indeed all the nonzero target lines on active sublists then lie in the rationalized family, and the linear conditions of membership admit rational specialization preserving the required nonzero minors.

We can therefore assume all five lists have deficiency one and at least four distinct directions which cannot simultaneously be made rational. The binary and two-class arguments in [the large-fiber proof](fibers.md) apply to any of these active lists. They only require activity and the presence of every label at each of the list's sites. Each binary level covers all its sites, with one or two labels apiece. If the level has at least two labels it is active over the projection, so admissibility forces an extra rational row. Only one extra dimension is available since the binary reading is constant on the level. Thus every level is rational hollow with the projection and at most one extra row.

### A hexagon obstruction

In any one list there cannot be three collinear occupied sites. On either binary level these would have at most four labels by the two-dimensional bound, giving at most eight in total instead of at least nine.

Nor can all six sites

$$
q+e_j-e_k\qquad (j,k\in T,\ j\ne k,\ |T|=3)
$$

occur in one list. Here $q$ is any fixed point and $e_j$ are coordinate vectors. The three opposite pairs and the two directed triangles all average to $q$. Each family partitions the six sites. Some binary level has at least three doubles. On this level use its rational extra row as a scalar height, restricted to the six sites.

There is an integral signed representation of $q$ by subtracting a pair sum from a triangle sum. Translate the height so this representation has value zero and rescale so the image of all integral affine relations on the six sites with their labels is $\mathbb Z$. The image is nonzero by the doubles. Positive averages at $q$ using every label form a nonempty open interval avoiding $\mathbb Z$. Indeed we may average the opposite pairs and split the weights positively, and a double allows variation. The interval is open by perturbation at every such positive choice. After another integral translation all averages at $q$, even allowing zero weights, lie in $[0,1]$ by mixing with a positive choice.

For a pair or triangle of length $m$, sum the lowest available heights and also the highest. Both sums are integers in $[0,m]$, since subtracting $m$ copies of a fixed signed representation gives an integral relation. Their difference is at least the number of doubles on that cycle.

Some triangle has at least two doubles. Its interval of sums touches $0$ or $3$. We claim some opposite pair touches the same endpoint after dividing by the respective lengths.

* If a pair contains two doubles, it touches both endpoints.
* Otherwise each pair has exactly one double and there are three doubles in total. If the chosen triangle has three doubles it touches both endpoints and every pair touches at least one. In the remaining case the triangle has two doubles and the other one has one. Reflect the heights about $1/2$ if needed so the chosen triangle has lower sum zero. If every pair avoids zero, all three pair lower sums equal one. By the two partitions the other triangle has lower sum three, impossible with its double.

Choose the labels attaining the common endpoint. A positive mixture of the two cycle averages and the signed triangle sum minus pair sum agree on the projection and the height. Their support is contained in the union of the chosen labels, with the positive side using every label of that union. This contradicts hollowness and proves the obstruction.

### Counting the sites

Write $\mathbf 1$ for the vector of five ones. Let $C_0$ count the occupied centers $\mathbf 1-e_i$, and let $m$ count the missing sites among the thirty possibilities

$$
F_{ij,k}=\mathbf 1-e_i-e_j+e_k
\qquad (i<j,\ k\notin\{i,j\}).
$$

Write $E_{31},E_{22}$ for the numbers of occupied permutations of $(3,1,0,0,0)$ and $(2,2,0,0,0)$ respectively.

Each of the twenty sections $x_i=0,\ x_l=1$ for distinct $i,l$ has at most five occupied sites. Its remaining three entries sum to three. The possibilities are the center, the six permutations of $(2,1,0)$ forming the hexagon above, and the three corners of this triangle. With no corners and no center the hexagon obstruction gives the bound. With the center, at most three hexagon sites occur by the opposite pairs. With one corner at most four hexagon sites occur, since on each of its two sides at most one intermediate site is allowed. With two corners the joining side loses both intermediate sites and each other side loses at least one, leaving at most two hexagon sites. With three corners none remain. These bounds in combination give at most five in every case.

Counting incidences in the twenty sections gives

$$
4(30-m)+4C_0+3E_{31}\le100,\qquad
m\ge 5+C_0+\tfrac34 E_{31}.
$$

If all five directions are distinct, the [pentagon argument](cliques.md#five-vertices-would-have-to-form-a-pentagon) shows that the determinant classes form complementary five-cycles. Every shared site has exactly three labels, and there are no triple intersections. Indeed a common site of three distinct directions makes their three determinants proportional over $\mathbb Q$ by using two independent height differences as a frame. Neither five-cycle contains a triangle. Thus only centers and $F$ sites occur. For each occupied center, each of its four sections above misses at least three hexagon sites. Every other section misses at least one. Consequently $4m\ge20+8C_0$ and the population is bounded by

$$
3(30-m)+4C_0\le75-2C_0 .
$$

If exactly four directions occur, one direction is repeated. Choosing either representative of that direction gives an irrational quartet. By the [quartet restrictions](fibers.md#the-four-cycle-condition) a site belongs to at most two distinct directions, and any site shared by distinct directions has exactly three labels. A site with three zero coordinates must therefore have both repeated indices among its zeros. There are at most six possibilities of type $31$ and three of type $22$. For each fixed pair of nonzero indices the two positions of type $31$ and their midpoint of type $22$ are collinear on a facet, so $E_{31}+E_{22}\le6$. A site with four zeros is impossible. Write $a,b$ for the repeated indices. Among the $F$ sites at most three can have more than three labels, namely those with zeros $a,b$. Every pair of occupied type $22$ sites has its midpoint at one of these three positions, different for each pair. The no-three-collinear test excludes these midpoints. Thus the excess $e$ above three on occupied $F$ sites is at most $3-\binom{E_{22}}2$.

There is also an extra loss in the section count. In every section $x_i=0,x_l=1$ with $l\in\{a,b\}$ there is no type $31$ site, since such a site needs both repeated indices among its zeros. If the section has a center, it therefore costs at most four by the opposite pairs. Each occupied center is in at least one such section. All but at most two are in two such sections. Consequently, writing $F=30-m$,
$$
 4F+4C_0+3E_{31}+\max(C_0,2C_0-2)\le100.
$$
Combining this with $N\le3F+e+4C_0+3E_{31}+3E_{22}$ gives at most $83,85,86,86$ labels for $E_{22}=0,1,2,3$ respectively. For instance one can loop over $0\le C_0\le5$ and $0\le E_{31}\le6-E_{22}$, using the integer part of the section bound for $F$. The [Lean arithmetic](../../../TetraStereo/Combinatorics/ZakharovSixEscape.lean) checks the ceilings 75 and 86 from the stated inequalities.

In particular this simplex case cannot supply a six-dimensional counterexample at $N\ge97$. The argument does not classify four-dimensional hollow projections, and the assumptions on populations, activity and intersections remain essential to the proof.

## An exceptional quartet that requires changing the tables

The exceptional equalities $A=B=0$ can obstruct much more than the rank test. The following example has 204 labels in projection dimension 60. The obstruction concerns **preserving the local readings**. We give a different rational lift at the end.

Use the quartet coordinates and the choices of $m_i$ above with

$$
b=-1,\qquad c=1,\qquad d=2,\qquad u=3,\qquad t^2-t+3=0 .
$$

Here $K=\mathbb Q(t)$ and $A=B=0$, $C=5$, $D=1$. The directions have irrational cross-ratio since $\Delta_{12}\Delta_{34}/(\Delta_{13}\Delta_{24})$ is a nonzero rational multiple of $t$.

### The projected sites

Give each edge $ij$ a public coordinate from the following three groups.

| Public coordinate | Edges |
|---|---|
| $P$ | $12,13,23$ |
| $Q$ | $24,34$ |
| $R$ | $14$ |

For each edge except $14$ take three shared vertices. They each have a one in the prescribed public coordinate, and in a pair of coordinates private to this edge they have respectively $(1,0),(0,1),(1,1)$. For $14$ take the single vertex with just a one in coordinate $R$. All unspecified coordinates are zero. On each three-vertex edge the public unit vector belongs to the affine span, by adding the first two vertices and subtracting the third. In particular the three edge spans of $12,13,23$ all contain $P$, and the two of $24,34$ both contain $Q$, using the same symbols for their unit vectors.

At each support index $i$ take twelve more vertices, each a fresh coordinate unit vector private to $i$. Assign them weights

$$
1,1,1,1,1,1,1,6,12,24,48,96
$$

of sum 193. Let $s_i$ be the number of shared vertices incident to $i$, either seven or nine. Add one center $q_i$, the mean of the twelve private vertices with these weights and the $s_i$ shared vertices with weight one each. Its denominator is $M_i=193+s_i$. Put three labels at each of the $16+48+4$ sites. Define $S_i$ by its incident shared vertices, its private vertices and its center. The 48 private unit vectors and three public unit vectors span an affine space of dimension 50. The five pairs of edge coordinates contribute ten further independent directions.

**Claim.** The $S_i$ are exactly the maximal active supports. For a projected comparison let $z_i$ be the signed total on center $q_i$ and let $\rho_i\in[0,1)$ be the fractional part of $z_i/M_i$. A private unit coordinate equal to one forces a single vertex. Otherwise every private coordinate of weight $w$ is less than one and congruent to $w\rho_i$ modulo one. The seven weight-one positions give $7\sum_i\rho_i\le1$. The weight six now contributes exactly $6\rho_i$ at each $i$, giving $13\sum_i\rho_i\le1$. Each successive weight is less than the sum of all preceding weights, so induction gives the exact private entries $w\rho_i$ and $193\sum_i\rho_i\le1$.

If all residues vanish the mean is integral, hence a single vertex since every coordinate is in $[0,1]$ and all vertices are binary. Otherwise the private entries have positive total. Each public coordinate is less than one and congruent to $\sum_i n_i\rho_i$ where $n_i\le6$ counts incident vertices of that group. Thus it equals that sum. The public and private unit coordinates together sum to one on every site, so $\sum_i M_i\rho_i=1$. Exactly one residue is $1/M_i$ and the rest are zero. Each edge coordinate likewise equals its value at $q_i$, since the residue contribution is at most $2/M_i$ and the coordinate is less than one. For this last strict inequality, a positive private entry forces some positive mass on a private vertex or a center, where each edge coordinate is strictly below one.

Consequently the mean is $q_i$. The zero coordinates exclude every site outside $S_i$. If the positive side uses any sites other than $q_i$, condition it on those exterior sites. Its mean is still $q_i$. It uses every private vertex with its prescribed weight divided by $M_i$, and total shared weight $s_i/M_i$. Conversely each $S_i$ is active by mixing its center and the given representation. This proves the claim.

### Realizing the local readings

Use the vectors $V_{ij}$ in the quartet calculation. There are affine functions $W_i$ with differences $W_j-W_i=V_{ij}$ on every edge. At $P$ set $W_1=0,W_2=V_{12},W_3=V_{13}$, which works since $V_{12}=V_{13}$ and $V_{23}=0$. At $Q$ set $W_4=0,W_2=-V_{24},W_3=-V_{34}$. At $R$ set $W_1=0,W_4=V_{14}$. Extend linearly using just these public coordinates and setting unspecified values to zero.

On a shared vertex solve for the three heights $y$ by giving

$$
r_i=\ell_i(y+W_i(x)),\qquad r_j=\ell_j(y+W_j(x))
$$

all binary pairs except $(1-k,1-k)$ on an edge of class $k$. Take $h_{ia}=D_a m_i(y+W_i(x))$ on level $r_i=a$. The equations defining $V_{ij}$ give the two selected values $p(\alpha_{ij}),-q(\alpha_{ij})$ from the quartet calculation, and the second label on a double differs by $(1-2k)D_k/\Delta_{ij}$. Explicitly the ordered tables are as follows.

| $ij$ | $h_{i0}$ | $h_{i1}$ |
|---|---|---|
| 12 | 0 | 0, 1 |
| 13 | 0, 1 | 1 |
| 14 | $-1/3,1/3$ | 0 |
| 21 | 0 | $-1,0$ |
| 23 | $-1,0$ | $-1$ |
| 24 | $-1$ | $-1,1$ |
| 31 | 0, 1 | 3 |
| 32 | 0, 1 | 0 |
| 34 | 1 | $-2,0$ |
| 41 | $2/3,4/3$ | 0 |
| 42 | 0 | $-2,0$ |
| 43 | $4/3$ | $4/3,10/3$ |

For integer readings $H_{ia}$ use the following functions of $h=h_{ia}$, all taking values in $[0,8]$ on the displayed tables.

| $i$ | $a=0$ | $a=1$ |
|---|---|---|
| 1 | $3h+1$ | $h$ |
| 2 | $h+1$ | $h+1$ |
| 3 | $h$ | $h+2$ |
| 4 | $3h/2$ | $3h/2+3$ |

At the private vertices of each support, split the weights into two groups of totals 97 and 96 by grouping the last weight with one weight-one vertex. In the first group put a singleton on level zero and a double on level one, reversing the rule in the second group. Every double takes $H$ values zero and one. In each group one weight-one singleton takes value one and the remaining singletons take zero. At the center use any three binary pairs $(r_i,H_{ia})$ with $a=r_i$. All these assignments uniquely determine $y$ since $\ell_i,m_i$ are independent.

Each $S_i$ has deficiency one. Both levels have doubles with nonzero rational gaps in $h$, so the gaps in $m_i y$ on the two levels have irrational ratio. A rational reading can only have height coefficient proportional to $\ell_i$. The binary row provides one such nonconstant reading modulo the projection.

For admissibility a comparison must be contained in one $S_i$. The binary row forces one level and $H$ then has an integral signed value. At a single site the one or two labels in this level are separated. For a mixed comparison at $q_i$ the conditional exterior mean of $H$ is strictly positive by the distinguished singleton. It is at most

$$
\frac{97+1+8s_i}{193+s_i}<1 .
$$

Mixing with any center values in $[0,1]$ leaves a strictly intermediate value. This proves admissibility.

### Impossibility even with new primary directions

Suppose rational heights $y'$ could reproduce these tables after arbitrary separate permutations of the labels at a site in each support. Allow arbitrary rational independent rows $p_i,m'_i$ normalized to determinant one, rational affine functions $F_i,G_{ia}$ and nonzero rational factors $\lambda_{ia}$. We require on each locally permuted label

$$
p_i y'+F_i(x)=a,\qquad
m'_i y'+G_{ia}(x)=\lambda_{ia} h_{ia}.
$$

This formulation allows a global flip of the binary reading on a support by undoing it first, and absorbs all extra multiples of the primary reading in the secondary affine terms.

Two proportional rows $p_i,p_j$ must coincide. At a shared vertex the binary ranges have the same width and the doubled level has the same name, excluding a sign reversal. In this case $F_i,F_j$ agree there and the double gap has the same absolute secondary value since $m'_i-m'_j$ is proportional to $p_i$. If the rows are independent, the gap on either side after rescaling is $1/|\det(p_i,p_j)|$ by the binary square. Thus the magnitudes $|\lambda_{ia}|$ agree on every edge of class $a$. Both color paths are connected. Write $U$ for the common magnitude at zero and $V$ for that at one. The gap magnitudes in edge order are

$$
\begin{array}{c|cccccc}
ij&12&13&14&23&24&34\\ \hline
 &V&U&2U/3&U&2V&2V .
\end{array}
$$

Four distinct rows are impossible. Plücker on their determinants would give $U^2\pm UV\pm3V^2=0$ after clearing denominators. Neither discriminant $-11,13$ is a rational square.

Here is the additional restriction when $p_j=p_l$ is independent of $p_i$ and the spans of edges $ij,il$ have a common point. For each such edge form

$$
T_{ij}=\lambda_{i1}s_{i1,j}-\lambda_{i0}s_{i0,j},
$$

where $s$ denotes the mean of the corresponding table entry. Then $T_{ij}=T_{il}$. Indeed write $p_j=\gamma p_i+\delta m'_i$ with $\delta\ne0$. At a vertex on $ij$ the difference of the mean $j$ readings on levels one and zero of $i$ is $-1/2$ for either color of edge, by the three binary corners. Therefore

$$
-1/2=\gamma+\delta\big(T_{ij}-G_{i1}(x)+G_{i0}(x)\big).
$$

The identity extends to the affine span. The equation for $il$ has the same coefficients, so evaluation at the common point proves the equality.

* If $p_1=p_2$ and $p_3$ is different, apply the equality at $P$ with $i=3$. The two level-zero means coincide but the singleton values on level one differ by three. This is impossible. Thus $p_1=p_2$ forces $p_3=p_2$.
* If $p_2=p_3$ and $p_4$ is different, apply the equality at $Q$ with $i=4$. It gives $-\lambda_{41}=(7\lambda_{41}-4\lambda_{40})/3$, so $U/V=5/2$. If $p_1$ differs from $p_2$, the equal determinants on $12,13$ give $U/V=1$. If it coincides, those on $14,24$ give $U/V=3$. Both contradict the equality. Thus $p_2=p_3$ forces $p_4=p_2$ and then $p_1=p_2$ by the unequal gaps on $13,14$.

If the rows are not all equal we are left with $p_1\ne p_2$ and $p_2\ne p_3$. Equality on $14$ would equate the gaps on $12,24$. Equality on $13$ would force $U=V$ by $12,23$ but $U=3V$ by $14,34$, since equality on $14$ is excluded. Equality on $34$ would equate the gaps on $13,14$. Finally equality on $24$ would give $V=2U/3$ and $U=2V$ by comparing with $1$ and $3$. Thus no such repetition is possible.

If all rows coincide, choose the same $m'_i$ throughout, absorbing multiples of the primary reading in the affine terms. On any edge the corrected unordered level-one entries then agree, and the agreement extends to the affine span by equality of means and gaps. At $P$, edge $12$ has a common double of gap $V$. The singleton on $13$ equals an endpoint of this double by the table at $1$. The singleton on $23$ also equals an endpoint by the table at $2$. But their difference has magnitude $3V$ by the table at $3$. This is impossible.

### Changing the tables suffices here

Give every site any three distinct binary pairs, arranging on the private vertices of each support that every pair is omitted somewhere. A comparison would force a common binary pair. At one site this forces a single label, and at a center a mixed comparison must use every private vertex, which forbids a common pair. This proves the rational replacement. The example leaves open both a general replacement with new tables and the size of a possible obstruction in projection dimension four.

## Removing all conditions on the fifth facet

**Theorem.** In the integral $4\Delta_4$ model, suppose just four of the facet lists are active, meet one another pairwise, have deficiency one and have distinct directions with irrational cross-ratio. Assume at least three labels at every occupied site on these four lists. No assumption on the remaining facet's activity, intersections or readings is needed. Its private center can have any allowed population. Then $N\le L(6)$.

This includes the case of exactly four maximal active supports given by these facets, without assuming that the affine matching equations are solvable. [Lean](../../../TetraStereo/Combinatorics/ZakharovSixFourFacets.lean) checks the 53-site inventory with repetitions, the 16 sections, the 24 midpoint tests and the bound on the number of labels in `SimplexFour.labels_bound`. Its hypotheses include the site restrictions, load caps, line and hexagon exclusions and the bound on the fifth facet. Their geometric justification remains a written proof.

Number the four lists $1,2,3,4$. By the binary and determinant argument any site common to two of them carries exactly three labels and no site belongs to three. Within any of these four lists the no-three-collinear and hexagon tests above hold. Write $M$ for the number of labels with $x_5>0$. The fifth facet carries at most $L(5)$ by its lifted dimension. Consequently if $N>L(6)$ then $N\ge97$ and $N<2M$ by doubling.

Use $F_{ij,k}$ as before. The complete inventory of **sites**, with $i,j,k$ in the first four indices, is

| Fifth coordinate | Type | Count | Label cap per site |
|---|---|---:|---:|
| 2 | $F_{ij,5}$ | $T$ | 3 |
| 1 | $F_{ij,k}$ | $F$ | 3 |
| 1 | $\mathbf1-e_i$ | $C$ | 4 |
| 0 | $F_{i5,k}$ | $G$ | 4 |
| 0 | permutations of $31$ on two axes | $A$ | 3 |
| 0 | permutations of $22$ on two axes | $B$ | 3 |
| 0 | $\mathbf1-e_5$ | at most 1 | 4 |

Indeed three zeros among indices one through four are forbidden. Hence
$$
 T\le6,\quad C\le4,\quad B\le6,\quad M\le3(T+F)+4C,\quad
 N-M\le4G+3(A+B)+4 .
$$

In the four sections $x_i=0,x_5=1$ there are no corners since a corner would have three of the first four entries zero. Each such section costs at most five sites and one with a center at most four. Each $F$ is counted twice and each $C$ once, giving $2F+C\le20-C$. Count instead all sixteen sections $x_i=0,x_l=1$ with $i\le4$ and $l\ne i$. We still save at least $C$ positions. Each $G$ counts twice because only one of its two zeros is among the first four indices. Each $A$ counts twice for the same reason applied to its three zeros. Thus
$$
                   F+C\le10,\qquad 4(T+F+C)+2(G+A)+C\le80.
$$

Two more constraints come from unoccupied midpoints.

* View the $B$ positions as edges on four vertices. Each pair of incident edges has a distinct midpoint of type $G$ on a common active facet, so this midpoint must be absent. At five edges the degrees are $3,3,2,2$ and eight of the twelve possible $G$ positions disappear. At six edges all twelve disappear. Thus $B\ge5$ implies $G\le4$, and $B=6$ implies $G=0$.
* If $C=4$, every $F_{ij,5}$ forbids $F_{i5,j}$ and $F_{j5,i}$, since their respective midpoints with it are the two centers at $i,j$. The forbidden positions are distinct, so $G+2T\le12$.

Now $M\ge49$, so $T+F+C$ is either 16 or 15 with $C=4$. At 16 one has $C\ge1$, $G+A\le7$, and $M\le52$. For $B\le4$ the fifth facet costs at most $28+12+4=44$. At five or six use the first midpoint constraint to get at most $21+4+15+4=44$ or $21+18+4=43$. In every case $N\le96$.

At 15 one has $M=49$, $G+A\le8$, $T\ge5$ and therefore $G\le2$. The fifth facet costs at most $24+2+18+4=48$. Equality in this estimate would force $B=6$ and $G=2$, which are incompatible. Thus $N\le96$ again, a contradiction. $\square$
