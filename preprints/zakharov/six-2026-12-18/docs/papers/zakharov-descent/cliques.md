# Six pairwise intersecting supports with large fibers

[Descent](README.md) · [Binary levels and four directions](fibers.md)

**Theorem.** Consider the two-free-coordinate situation with six or more distinct forced directions, represented by maximal active supports intersecting pairwise. Suppose every projected site on their union carries at least three labels. Then **all these directions can be made rational at once**. In particular if such a family represents all the forced directions, rational descent follows, however many there are.

Here a forced direction corresponds to a maximal active support of deficiency one. Equivalently one may use the kernel line or its annihilating functional since they are related by a fixed projective change. Use the normalized rational gains $\ell_i$ of the [large-fiber argument](fibers.md). Color edge $ij$ by the coset of $\det(\ell_i,\ell_j)$ in $K^\times/\mathbb Q^\times$, where $K=\overline{\mathbb Q}$. The sign of the determinant has no effect.

We use two properties proved there.

1. At most two colors occur at any one vertex.
2. On any four vertices whose directions cannot simultaneously be made rational, precisely two colors occur, each forming a path on four vertices.

Call a set rationalizable if one projective coordinate change sends all its directions into $\mathbb P^1(\mathbb Q)$. Two rationalizable subsets with at least three common vertices have rationalizable union. Normalize their three common directions to $0,\infty,1$ in the same order. Uniqueness makes the normalizations agree on the entire projective line, and the normalizing transformation of three rational points can be taken rational. In particular a nonrationalizable set contains a nonrationalizable quartet.

## Five vertices would have to form a pentagon

Take five vertices which are not rationalizable. Fix a nonrationalizable quartet. Its red and blue paths touch every vertex, so by property 1 all edges from the fifth vertex are also red or blue. At most one deletion gives a rationalizable quartet, by the three-vertex overlap observation. Thus at least four deletions give a red path and a blue path.

Let $m$ be the number of red edges. Each of those four deleted vertices has red degree $d=m-3$, since its deletion leaves three red edges. The remaining vertex has red degree $2m-4d=6-2d$, so $d$ is 1, 2 or 3. For $d=1$ the red graph is a star and for $d=3$ it is a four-clique with an isolated vertex. Neither permits the four specified deletions. For $d=2$ the graph is a simple two-regular graph on five vertices, hence a five-cycle. Blue is its complementary five-cycle.

## Six vertices are impossible in this pattern

Suppose some quartet is not rationalizable. Take any two further vertices $u,v$. Together with the quartet each separately completes the same red path to a five-cycle. Thus both have exactly the same red neighbors in the quartet, namely the two endpoints of the path. Their mutual edge also has one of these two colors since they already see both.

Choose any three members of the quartet and combine them with $u,v$. This five-set is rationalizable. Otherwise the red graph would be a five-cycle, in which no two vertices have identical neighbors among the other three. Adjacent vertices in a five-cycle have distinct remaining neighbors, and nonadjacent ones have only one of their two neighbors in common. Taking two different triples now gives rationalizable five-sets intersecting in four vertices. Their union contains the original quartet, a contradiction.

Consequently every quartet is rationalizable. Fixing three directions makes the same normalization work for all the others. For two free coordinates, all active subspaces of positive deficiency have the direction of some maximal one. With all the directions rationalized, the inclusions $f(H_i)\subseteq A_i$ in the [rank reduction](README.md#convert-the-local-conditions-to-dimensions-of-images) are rational linear conditions. Specializing while preserving the nonzero minors in (2) of that argument proves the last assertion. $\square$

The proof also works along a chain of such collections, provided each new collection shares at least three directions with the union already rationalized. The hypotheses leave sparse intersection patterns, small fibers, and isolated four- or five-direction groups unresolved.

## Replacing the levels around cycles

There is a second way to deal with the exceptional five-cycle. It applies to other intersection graphs as well. It uses new readings, so the original directions may stay irrational.

Assume two free coordinates. Suppose that **all** maximal active supports $S_i$ have deficiency one, every site they use has at least three labels, and intersecting supports have distinct directions. Assume also that every support sees two different determinant classes among its neighbors. Form an auxiliary graph with one vertex per determinant class, joining the two classes that occur at any one support.

**Proposition.** If this auxiliary graph is bipartite and, on each support, the sites it shares with the other supports together form an affinely independent set in the projection, there is a rational hollow lift in the same dimension. No acyclicity assumption on the intersections is needed.

Use the two colors $c=0,1$ of the auxiliary graph. Each support sees exactly one class of each color. Use the [binary readings](fibers.md#the-binary-reading) $r_i=\ell_i y+f_i(b)$, flipping the values where necessary so that an edge of color $c$ corresponds to a double on level $c$. This convention is well-defined. By the two-class argument a given level can have doubles on shared sites of at most one class. Both classes occur at each support and every shared site has a double, so the association is a bijection. In particular a shared site has exactly three labels. At a site in more than two supports all incident edges have the same class, since at each support only one of its levels is doubled at that site. Thus all supports there prescribe the same two populations after flipping.

For each support and color take a rational-valued secondary reading
$$
h_{ic}=m_{ic}y+g_{ic}(b)
$$
on that level, independent of the projection there. It exists by the argument in [the four-support proof](fibers.md#replacing-the-readings-on-an-exceptional-quartet). The level is rational hollow with the projected rows and $h_{ic}$. Write $d_{ic}=\det(\ell_i,m_{ic})\ne0$. On a common double of color $c$ for the edge $ij$, the gap in $h_{ic}$ is, up to sign,
$$
d_{ic}/\Delta_{ij},\qquad \Delta_{ij}=\det(\ell_i,\ell_j).
$$
Indeed the difference of its two height vectors is killed by $\ell_i$ and has value $\pm1$ under $\ell_j$. This calculation also shows that $d_{ic}$ belongs to the same determinant class as $\Delta_{ij}$, since the gap is a nonzero rational number.

Choose a single representative $D$ of each determinant class. Multiply $h_{ic}$ by the rational scalar $D/d_{ic}$ for the class at $i$ of color $c$. Both supports now have the **same unordered gap** $\pm D/\Delta_{ij}$ at each common double. This formula works simultaneously around every cycle, without having to solve for the scales in sequence. At a site common to more than two supports the gap agreement is pairwise and hence simultaneous.

For each shared site and level set the desired value to zero on a singleton, and the two desired values to zero and the positive gap on a double. Each support can meet these specifications by a translation at each of its shared sites. The translations extend to rational affine functions of the projection by the independence assumption. Apply them separately on each support and level. As in the four-support proof, labels at a single site can be permuted freely since only the projection and the population there are prescribed. Give each label its binary color and the adjusted secondary value. Any comparison must lie in a maximal active support and then in one level, contradicting that level's hollowness. This proves the proposition.

**Corollary.** With two free coordinates, assume all maximal active supports have deficiency one and distinct directions, meet pairwise, and use only sites of multiplicity at least three. If the shared sites on each support are affinely independent, rational descent holds for every number of supports. With at most three directions or at least six, or whenever all directions are rationalizable, the rank argument suffices. Otherwise there are four or five supports. The two complementary paths or the two complementary five-cycles give exactly two determinant classes, with both at every vertex. Thus the auxiliary graph consists of a single edge and the proposition applies.

### A linear test when the shared sites are dependent

Keep the hypotheses of the proposition except for affine independence. Fix a coloring and the scaled readings above. Write $s_{ic}(b)$ for the mean of the one or two scaled secondary values at the shared site $b$ on level $c$. For each $c$, make a graph on the supports using just those intersections that have doubles of color $c$. Choose one nonzero scalar $\lambda_{Ec}$ per connected component $E$ of this graph, including isolated vertices. Write $E(i,c)$ for the component of $i$. Choose signs $\epsilon_{ic}\in\{-1,1\}$ independently. Seek rational affine functions $a_{ic}$ of the projected site such that for all shared sites $b$ of $i,j$ and **both** colors,
$$
a_{ic}(b)+\epsilon_{ic}\lambda_{E(i,c),c}s_{ic}(b)
=
a_{jc}(b)+\epsilon_{jc}\lambda_{E(j,c),c}s_{jc}(b).
$$

For each of finitely many sign choices these are rational homogeneous linear equations, with the additional condition that every $\lambda$ is nonzero. Test by Gaussian elimination. It suffices that no required scalar be identically zero on the solution space, since a finite union of proper linear subspaces cannot cover a rational vector space.

The test is exact for reusing the chosen level populations and secondary readings up to nonzero rescaling, affine translation, and permutations at each site. Indeed on a double the scaled gaps already match in absolute value, so further multipliers must have the same absolute value along every edge of the corresponding color. This forces precisely the component factors and signs above. At singletons, or at doubles once gaps match, agreement of the displayed means is necessary and sufficient. Success produces the rational lift. Failure does not rule out a change in the populations, secondary readings, or projection.
