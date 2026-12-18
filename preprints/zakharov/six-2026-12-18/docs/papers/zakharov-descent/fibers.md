# What changes when every projected site has at least three labels?

[Descent](README.md) · [Six pairwise intersecting supports](cliques.md) · [A different obstruction with pairs](rigid.md)

**Result.** With two free coordinates, a maximal active support of deficiency one over sites of multiplicity at least three has a binary affine reading on its entire support. Its two levels constrain the directions on all neighboring supports. In a quartet with four distinct directions and pairwise intersections, an irrational cross-ratio requires two complementary paths of determinant classes, and the cross-ratio must be quadratic. Every common site then has exactly three labels, and no three supports meet. An example below realizes the exceptional pattern. In that example, changing the readings gives a rational configuration on the same projected labels.

## The binary reading

Use the [admissibility and activity definitions](README.md#what-must-be-proved) with $K=\overline{\mathbb Q}$. Write a label as $(b,y)$, with $b$ its rational projection (including a constant coordinate) and $y\in K^2$ the free coordinates. A site means a distinct $b$. An active support admits strictly positive weights and signed integer coefficients, both of sum one, giving the same projected mean. A maximal active support contains all labels at every one of its sites. Indeed we can split positive weights between identical projections and extend the integer coefficients by zero.

Let $S$ be such a support, of deficiency one. Suppose every site in $S$ carries at least three labels. Three labels at one site have affinely independent heights over $K$. To see this, there are no duplicates by admissibility. If the three are collinear, their restricted rational row space has dimension at most two. If only constants occur the test fails immediately. Otherwise a single rational coordinate distinguishes the labels by rationally parametrizing the line, and its middle value has a strictly positive representation using all three labels as well as a signed representation by itself. Both conclusions violate admissibility. Moreover every site has at most four labels by the two-dimensional bound $W(2)=4$ in [Kryeziu, §3.3](https://arxiv.org/pdf/2612.26343#page=11).

Consequently the full row rank on $S$ exceeds the base rank by two, and there is exactly one additional rational-valued row modulo rational base rows. Choose it in the form $r=\ell y+f(b)$, with $f$ a linear form over $K$ and $0\ne\ell\in(K^2)^*$. Multiply by a positive rational scalar so that the image under $r$ of all **integral** relations among the base columns on $S$ is precisely $\mathbb Z$. This is possible since that image is a nonzero finitely generated subgroup of $\mathbb Q$. The group is nonzero already on within-site differences. In particular all differences of values at any fixed site are integers.

Fix a projected mean $q$ witnessing activity on $S$. The values of $r$ on signed representations of $q$ are exactly a coset of $\mathbb Z$. Fix any strictly positive site weights $\theta_b$ of sum one giving $q$. Split each weight in all possible strictly positive ways over its labels. The resulting values of $r$ fill the open interval
$$
\left(\sum_b\theta_b m_b,\ \sum_b\theta_b M_b\right),
\qquad m_b=\min_{(b,y)\in S} r,\quad M_b=\max_{(b,y)\in S}r .
$$
Indeed the height triangle at every site spans the plane, so each range is nontrivial. At one site every intermediate value is attained with all labels positive by giving sufficiently small weights to the nonextremal choices and solving on the two extremes. Each width $M_b-m_b$ is an integer at least one. The open interval avoids the entire signed coset, since agreement on $r$ and the base gives agreement on all rational rows of $S$. Therefore it has length exactly one and each width is one.

As the weights vary over the convex set of strictly positive site representations of $q$, the left endpoint stays in the same discrete coset and is constant. Perturb a positive weight vector in both directions along any real relation on the base sites. This shows that $(m_b)$ annihilates every such relation and hence is a rational affine reading of the base, by rational linear algebra. Subtract it. We now have a reading
$$
r_i(b,y)=\ell_i y+f_i(b)\in\{0,1\}
$$
taking both values at **every** site of the support $S_i=S$. Each level at a site has either one or two labels, since it lies on a line. At least one level has two.

## Why only two determinant classes can occur at one support

Suppose $S_i$ meets another support $S_j$ satisfying the same hypotheses, with independent $\ell_i,\ell_j$. Put $\Delta_{ij}=\det(\ell_i,\ell_j)$ in a common basis of the free coordinates. At every shared site the pairs $(r_i,r_j)$ distinguish the labels because the two functionals are independent. Thus the site uses three or four corners of a binary square.

Fix a level $c$ of $r_i$ which has two labels at some site. This level still occupies every site of $S_i$, so it is itself active over the base. To see this, sum both representations of $q$ by site and redistribute them within the level, preserving strict positivity for the positive representation. The level contains at least two labels. It must acquire a rational row above the base. Since $r_i$ is constant on it, such a row has height coefficient $m$ independent of $\ell_i$. For a difference $w$ between two labels at the same site in this level, $m w$ is nonzero rational and $\ell_i w=0$. Hence all these differences are rational multiples of one another. At any site also on $S_j$, $\ell_j w=\pm1$ by the square description. Writing $w=\lambda(-\ell_{i,2},\ell_{i,1})$ gives $\lambda\Delta_{ij}=\pm1$. Thus all neighbors sharing a double in this level have the same determinant class in $K^\times/\mathbb Q^\times$. There are at most two incident classes, one per level. A common site with four labels uses both levels and forces a single class on all incident edges.

If there are at least two sites, either level contains at least two labels automatically. With a single site, the preceding argument about a level is used only when that level contains a pair.

## The four-cycle condition

Suppose $S_1,\ldots,S_4$ meet pairwise, with four pairwise independent directions. Color $ij$ by the class of $\Delta_{ij}$. If any two of the following three products have equal class then all three do, by the displayed Plücker identity,
$$
\Delta_{12}\Delta_{34}-\Delta_{13}\Delta_{24}+\Delta_{14}\Delta_{23}=0 .
$$
Indeed none of the terms vanishes. Their ratios, and hence every cross-ratio of this quartet, are then rational.

Assume from now on the cross-ratio is irrational. For each vertex $i$ draw an arrow to a neighbor $o(i)$ so that the other two incident colors agree. Such a choice exists by the two-class result. Reciprocal arrows, say $1\leftrightarrow2$, would give $13,14$ the same color and $23,24$ the same color. This makes the last two products proportional over $\mathbb Q$. A directed triangle, say $1\to2\to3\to1$, gives color equalities $13=14$, $12=24$ and $23=34$. Among $14,24,34$ some two colors agree, again giving two proportional products. Therefore the arrows form a directed four-cycle. If one vertex had just one color, we could redirect its arrow to its predecessor, which is impossible.

Label the cycle $1\to2\to3\to4\to1$. Its equalities are
$$
13=14=23,\qquad 12=24=34
$$
as colors. These are the two complementary paths. If $A,B$ are representatives of the two classes, the Plücker identity becomes a quadratic in $B/A$ with all three coefficients nonzero rational. The cross-ratio belongs to $\mathbb Q(B/A)$, so under the irrationality hypothesis it has degree exactly two.

A common four-label site is impossible by the single-class consequence. Three of the supports cannot share a site either. At three labels there, take two independent differences. In this common frame each of the three normalized forms has rational entries since its differences are binary differences. Hence all three determinants have the same class, whereas neither color contains a triangle. This proves the restrictions in the result.

## A realization of the exceptional four-cycle

The exceptional pattern really can occur in an admissible tuple. We construct one with 78 labels in dimension 23. The construction also illustrates which signs can be changed in a replacement.

Take $t^2-t+1=0$ and use
$$
\ell_1=(1,0),\quad \ell_2=(0,t),\quad
\ell_3=(-1/t,1),\quad \ell_4=(-1,1).
$$
Then $\Delta_{13}=\Delta_{14}=\Delta_{23}=1$ and $\Delta_{12}=\Delta_{24}=\Delta_{34}=t$. Take 22 simplex vertices, one for each unordered pair $ij$ and four private vertices for each $i$. Let $F_i$ consist of the three pair vertices incident to $i$ together with its four private ones, and let $q_i$ be their centroid. The projected sites are the 22 vertices and the four $q_i$. Each will carry three labels. Write $S_i$ for all labels over $F_i$ and $q_i$.

The only points in the simplex in the group generated by these sites are the sites themselves. In simplex coordinates reduce each coefficient of $q_i$ modulo seven to $r_i\in\{0,\ldots,6\}$. Its four private coordinates are each at least $r_i/7$ by nonnegativity. Thus either all residues are zero, giving a vertex, or just one is one, giving that centroid. Every active support therefore lies in some $S_i$, since positive representations of $q_i$ exclude all other centroids by their private coordinates. Every $S_i$ is active by mixing the centroid with the uniform mean on its vertices. They are precisely the maximal active supports.

At a pair vertex $ij$ let $c_i^j=1$ if the arrow from $i$ points to $j$, and $0$ otherwise. Choose three heights $y\in K^2$ by prescribing all corners of the square
$$
(\ell_i y,\ell_j y)\in\{0,1\}^2
$$
except $(1-c_i^j,1-c_j^i)$. Thus the level $c_i^j$ is doubled for $i$. At the four private vertices of $i$ arrange that the level $\ell_i y=0$ is doubled at two vertices, and the level $\ell_i y=1$ at the other two.

For each $i$ choose $m_i$ with $\det(\ell_i,m_i)=1$. For $c=0,1$ let $d_{i,c}$ be a signed determinant $\Delta_{ij}$ from any pair vertex where level $c$ is doubled. At every pair vertex with that same doubled level the determinant is $\pm d_{i,c}$. Hence the values of $d_{i,c}m_i y$ on a double there differ by $\pm1$. We can prescribe an affine correction $a_{i,c}(b)$ separately at every vertex of $F_i$ so that
$$
h_{i,c}(b,y)=d_{i,c}m_i y+a_{i,c}(b)
$$
is binary on the level. At a shared double use the correction giving values zero and one, and at a shared singleton use the correction giving zero. Set the corrections at private vertices to zero. At private vertices the labels themselves can be chosen by the independent equations $\ell_i y=c$, $h_{i,c}=u$. Use $u=0,1$ on doubles. On the two private singleton sites for each $c$ prescribe $u=0$ at one and $u=1$ at the other. Extend the corrections affinely using independence of the seven vertices. At $q_i$ take one double on level zero with values $0,1$ of $h_{i,0}$ and a singleton on level one with value zero of $h_{i,1}$, using the same independent equations.

Any forbidden comparison over a vertex is excluded by the two binary tests on an incident support. At a centroid a mixed positive representation must use labels from all seven vertices, unless it uses only the centroid labels, which are again separated by the two tests. On the support the binary row $\ell_i y$ forces a single level. Its binary row $h_{i,c}$ would have to be constant too, contrary to the two private singleton values. Thus the tuple is admissible.

Each $S_i$ has deficiency one. Any extra rational row independent of the base and $\ell_i y$ would take nonzero rational differences on every double in both levels. But these differences as vectors have ratio up to sign $d_{i,0}/d_{i,1}\notin\mathbb Q$. The global rational space is precisely the base, since its height coefficient would have to be proportional to all four independent-in-pairs functionals. In particular the four directions have irrational cross-ratio.

Preserving these particular local readings is impossible over $\mathbb Q$ in two free coordinates. Any replacement respecting the binary square patterns has four independent-in-pairs first functionals. Within each level its second prescribed reading forces identical vertical pair differences up to sign. Thus the six new determinants must have equal magnitudes within each path. If their two positive magnitudes are $A,B$, the Plücker identity forces $\pm B^2\pm AB\pm A^2=0$. No nonzero rational ratio $B/A$ solves such an equation, by the rational root test and the odd number of terms.

For a **rational replacement** let every site use three of the four binary height pairs. Among the four private vertices of each $i$, omit each pair once. A putative comparison forces one fixed binary pair. This identifies the label at a single vertex or centroid, and at a centroid no pair is available at all four private vertices. This works in the original dimension and keeps the projection. It uses different local readings. The example is far below the extremal size and supplies no counterexample to stabilization.

## Consequences in projection dimension four

Suppose the full rational projection has dimension four, with two free coordinates, and consider an irrational quartet satisfying the hypotheses above. At every common site of $S_i,S_j$ the doubled level of $r_i$ is determined by the color of edge $ij$. Indeed both incident colors at $i$ occur and a level accounts for at most one color. The same holds for $r_j$. Since there are exactly three labels, the missing corner of the binary square is the pair of the two singleton levels. **The same three corners occur at every site of that intersection.**

Select one common binary pair and take its label at every site of the intersection. Solving two independent affine equations shows that the free coordinates of these selected labels are affine functions over $K$ of their projections. Thus on every subset their rational row space is just the projected row space, by rational linear algebra. Admissibility implies that the projected sites on the intersection form a rational hollow set.

For the dimension count, every maximal active support contains every label in its projected affine span. To add such a label to a strictly positive representation, express its projection as a possibly signed affine combination of the old projections. Subtract a sufficiently small positive multiple of this combination and allot the same coefficient to the new label. The signed representation extends by zero. In the full rational projection the entire label set is inactive by admissibility. The four supports are therefore proper, with distinct affine spans of dimension at most three. Their pairwise intersections have dimension at most two. Each intersection has at most $L(2)=4$ sites by the preceding paragraph. Since there are no triple intersections, **at most $6\cdot4\cdot3=72$ labels belong to two or more members of the quartet**. A dimension-six counterexample, with at least 97 labels, would need at least 25 labels outside those intersections.

## Replacing the readings on an exceptional quartet

Here is an additional exclusion when $S_1,\ldots,S_4$ are **all** the maximal active supports and at each $i$ the sites in the union of its three intersections are affinely independent. It works in any projection dimension. Even in the irrational four-cycle, one can replace the readings and construct a rational lift with the same projection.

On each $S_i$ name the two levels by the two determinant colors. For this purpose flip a binary reading if necessary. On an intersection of color $c$ both supports have two labels in level $c$ and one in the other level at every site. The two local ways of partitioning the three labels need not agree. We are free to permute labels at the same site separately in each support while constructing a replacement.

For each support and each color choose a rational-valued secondary reading on that level, independent of the projected rows, as in the two-class proof. Such a reading exists because each level has doubles. It is injective on its doubles. The projection and this reading give a rational hollow configuration on that level. Indeed, the first reading is constant and the two height functionals are independent, so these rational rows span the entire evaluation space there over $K$, and similarly on every subset.

Fix one color. Its three edges form a tree on four vertices. On each such edge the gaps between the secondary readings of the two labels are constant up to sign over all common sites on that edge, for each incident support separately. This follows by evaluating the other primary reading on the double, which gives difference $\pm1$ in a fixed direction. Hence we may multiply each support's secondary reading in this color by a positive rational factor to match absolute gaps with its neighbors on the tree. Start with factor one at a root and use each edge once to prescribe the factor at its child. Repeat independently in the other color.

At each shared site choose the common target secondary values zero for a singleton and zero and the matched positive gap for a double. For each support and color these prescriptions require just a translation at every shared site after ordering the double by increasing value. The prescribed translations extend to one rational affine function of the projection by the independence hypothesis. Add this function to the scaled reading. This change preserves hollowness on that level. The modified values now fit together as unordered pairs of coordinates at each shared site, with no triple intersections to address. Use the two colors as a global binary first coordinate and these modified readings as the second coordinate. Assign any rational coordinates outside the four supports.

Any violation is contained in a maximal active support, and within that support in one binary level. On that support a permutation within the fibers identifies the level with its rational hollow replacement. This is impossible. In fact each entire global level is now rational hollow over the projection. In dimension six the total is consequently at most $2L(5)$.

In particular if each pairwise intersection consists of a **single site**, the independence hypothesis holds automatically. For a fixed $i$ the three sites are distinct. If they were collinear, the middle one could be expressed as a positive combination of the others. In the other support $S_j$ containing this middle site, replace a small portion of its weight in a positive representation by that combination. This gives a strictly larger active support, since neither endpoint belongs to $S_j$, a contradiction. The argument leaves intersections with more complicated affine dependencies unresolved.
