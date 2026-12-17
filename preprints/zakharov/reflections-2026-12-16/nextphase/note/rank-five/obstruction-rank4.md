# An incidence and tensor obstruction at 124 vertices

This is a proposed written proof of the bound $L(5)\le123$, conditional on two research preprints. It is pending review and has not been formalized.

**References.** Use Peng and Wu, [rank four](https://doi.org/10.5281/zenodo.25066650), Theorem 1.1 and Lemma 2.1 for the flat caps 2,4,9,32. Use Wu and Peng, [arbitrary rank](https://doi.org/10.5281/zenodo.25068162), Proposition 2.1, Lemmas 3.1 and 4.1, and the proof of Theorem 1.1 for the degree-four evaluation method. Both references are December 2026 preprints. The separation lemma below uses the two-slot contraction argument of the second preprint. Their bounds leave $42\le L(5)\le124$. In the second paper, 46 restricts exceptions to stabilization and is not an upper bound for $L(5)$.

Any larger candidate has a 124-point subset that remains a unit configuration by restriction of the comparison test. This subset must span dimension five by the four-dimensional cap of 32. Suppose $X$ is a unit configuration of size $N=124$ in its generated affine lattice $\mathbb Z^5$. Let $P$ be its hull. A maximal marked face $F$ is a face maximal among those with a nonvertex ambient lattice site in their relative interior. Write $U_F=X\cap F$, let $M$ be the number of these faces, and let $I(x)$ be the set of those faces containing $x$. Call $I(x)$ the carrier set, $|I(x)|$ its degree and a nonvertex lattice site private if it has degree one. The carrier set of a positive weighted average is the intersection of the carrier sets. Every nonvertex lattice site has a nonempty carrier set.

## Two uses of the slack

Let $V=\mathbb Q^6$ after homogenization, $e(x)=\bar x^{\otimes4}$, and $S=\operatorname{Sym}^4 V/\langle e(X)\rangle$. On intersecting faces the affine restrictions used in localization agree because their common vertices span the intersection. The second preprint gives $\dim S=126-124=2$ by independence of evaluations. Every degree-four relation on $X\cup Q$, where $Q$ consists of nonvertex lattice sites of $P$ whose carriers together use at most three maximal marked faces, is supported on $Q$ and the original vertices of those faces. In Lemma 4.1 its second test holds because

$$
124-3(32-5)=43>42=R_2(5).
$$

Both the two-dimensional quotient and this three-face test are specific to size 124 in the argument below.

**Claim.** For any specified carrier set of size one or two there are at most two nonvertex lattice sites with precisely that carrier set.

Otherwise take a relation of three such added sites modulo $X$ and localize it as above. With one carrier the contradiction follows from degree-four interpolation on its vertices plus three sites by Lemma 3.1(3). With two carriers $F,G$, multiply by a linear form exposing $G$. This leaves a cubic relation on $U_F$ with coefficient zero on $U_F\cap G$. The face $F\cap G$ contains an added point, so it is nonempty and has a vertex, which lies in $U_F\cap G$. Every nonzero cubic relation on $U_F$ has full support by Lemma 3.1(1) and interpolation in lower dimensions. Therefore all vertex coefficients outside $G$ vanish, and by symmetry all outside $F$ vanish. Interpolation on $F\cap G$ plus three sites now gives the contradiction. The same proof gives independence in $S$ for any one or two such sites with a common fixed carrier set.

There is a stronger conclusion. **A carrier pair has at most one nonvertex site with exactly that pair. Neither carrier of such a site can have two private sites.** Suppose three nonvertex sites in $F$ all have carrier sets contained in $\{F,G\}$, with at least one site shared by $F$ and $G$. Localize a relation as before and multiply by the form exposing $F$. The cubic relation on $U_G$ vanishes on $U_G\cap F$, so every coefficient outside $F$ is zero. Interpolation on $U_F$ plus three sites contradicts this. Include the obligatory private site of $F$ to deduce the assertions.

Therefore if $x$ has degree two, a repeated parity class through it has size at most five. Indeed if $I(x)=\{F,G\}$, all midpoints with $x$ are distinct and each has carrier set $\{F\},\{G\}$ or $\{F,G\}$. If the last pattern occurs, each of the other two occurs at most once, and otherwise each occurs at most twice.

## A degree count

Use 32 parity colors. Each maximal marked face consumes either one empty color or two singleton colors, disjointly across the faces. Indeed a relative-interior site $q$ has a color used only on its own face, by taking a midpoint. If that color occurs at a vertex $v$, it occurs at no second vertex since distinct midpoints with $q$ would give three private sites, counting $q$. The midpoint with $v$ gives a second relative-interior site. Its color is different, since otherwise another bisection gives a third private site. This proves the assertion. Applying the same argument to the second site shows that either its color is empty at vertices or it too is a singleton. A singleton vertex in these reserved colors has degree $|I(v)|$ at least one.

In a repeated color every vertex has positive degree, and every two carrier sets intersect, by taking midpoints. Write $n$ for the class size. Its total degree is at least $3n-4$.

* A vertex of degree one limits the color to three vertices by the private-site bound. With three vertices, if two have degree one then all three pair midpoints are distinct and private on their shared face. Thus the bound holds.
* Otherwise consider the vertices of degree two. Their two-element carrier sets are pairwise intersecting, hence are a star or three edges of a triangle. Each pattern occurs at most twice by the exact-carrier bound applied to three distinct pair midpoints. Two different patterns cannot both occur twice, because their four cross-pairs give at least three distinct midpoints, all private on their common carrier. This uses $|A+B|\ge |A|+|B|-1$ in a torsion-free vector space, seen by ordering along a generic real linear functional. In a star, four distinct patterns would give three distinct private sites by fixing one vertex. Hence at most four vertices have degree two.

If $e$ and $s$ count empty and singleton colors, the incidence total satisfies
$$
  32 M\ge D=\sum_F |U_F|\ge 3(124-s)-4(32-e-s)+\max(0,2M-2e)\ge244+4M.
$$
For the last inequality when $e<M$, use $s\ge2(M-e)$. In particular $M\ge9$. Also, after removing any vertices, the number of vertices left in repeated colors is at most the maximum size per repeated color times $32-M$, up to singleton colors. More precisely if all restricted classes have at most $c\ge2$ members, the total remaining size is at most $c(32-M)$ since every two reserved singletons count as only one slot.

## Interior cubic separation under cubic dependence

The following argument addresses the case of a degree-three dependence on a rank-four unit configuration $U$. A nonzero cubic evaluation relation $h$ has full support by Wu and Peng, Lemma 3.1. We claim that **every rational relative-interior point $q$ of its hull is cubically separable from $U$**.

Write $P_j$ for the evaluation space at $U$ of polynomials of degree at most $j$. We have
$$
P_2^\perp=h P_1,
$$
where multiplication is coordinatewise. Inclusion from right to left follows by cubic dependence. For the other inclusion clear the rational coordinate denominators and reduce modulo a sufficiently large prime $p$ keeping the ranks of evaluations, all entries of $h$ nonzero and the configuration $p$-hollow. The zero-sum indicator contracted against $p-2$ copies of $h$ gives a polynomial $B(u,v)$ of degree at most four equal to $\delta_{uv}/h(v)$ on $U^2$, as in Wu and Peng, Section 2. For $z\perp P_2$, the vector $Bz$ belongs to $P_1$, since the surviving monomials have degree at least three in $v$ and hence degree at most one in $u$. Thus $z\in h P_1$ modulo $p$, proving the dimension equality and the identity over the rationals.

Suppose $q$ is not cubically separable and translate $q$ to zero in four coordinates. Write $e_3(0)=\sum_{v\in U}\beta_v e_3(v)$ for homogenized cubic evaluations. All applications have rational $q$ and we work over the rationals. For every linear $\ell$ vanishing at zero, $\beta\ell\perp P_2$. Applying the duality to the four coordinate functions shows that there is an affine map $v\mapsto Av+b$ with
$$
   t_v v=Av+b,\qquad t_v=\beta_v/h_v .
$$

We first show that $b$ is cyclic for $A$. Let $W$ be the invariant subspace spanned by $A^j b$ for $j\ge0$. If $W$ is proper, every point outside $W$ projects to a nonzero eigenvector of the induced operator on the quotient. Pick one eigenvalue $t$ that occurs and a linear functional there vanishing on every other eigenspace and nonzero on some projected vertex of eigenvalue $t$. Pull it back and multiply $h$ by it. This gives a nonzero quadratic relation supported on
$$
    U_t=\{v\in U:t_v=t\}\subseteq \{v:(tI-A)v=b\}.
$$
Any set of at most seven vertices of $U$ interpolates quadratics. Indeed, from a target vertex, partition the difference vectors to the other at most six into two independent sets by the Rado–Horn theorem. The rank tests for dimensions one and two follow from the line and plane caps, and all larger ranks follow from the count. For each independent set there is an affine linear form vanishing on the corresponding other vertices and equal to one at the target. Multiply the two forms.

Thus $|U_t|\ge8$, forcing the displayed affine solution space to have dimension at least three by the plane cap. As $tI-A$ has rank at most one, $b$ belongs to its invariant image and $W$ has dimension at most one. For $t_v\ne t$, we have $(t-t_v)v=(tI-A)v-b$ in that same image. All such vertices lie on a line, at most two. If $tI-A$ has rank one, some vertex is outside its affine solution space by full rank. Multiplying $h$ by a defining affine form for that space gives a nonzero quadratic relation on at most two vertices, impossible. If the rank is zero, $A=tI$ and $b=0$. All $v$ are nonzero so $t_v=t$ for all $v$, contradicting $\sum\beta_v=1$ and $\sum h_v=0$.

Now $b$ is cyclic, hence $D(t_v)=\det(t_v I-A)\ne0$, since the image of a singular $t_v I-A$ would be a proper invariant subspace containing $b$. Consequently
$$
  v=\frac{\operatorname{adj}(t_v I-A)b}{D(t_v)}.
$$
The parameters are distinct. The four numerator components span the polynomials of degree at most three, since any linear dependence would put all vertices in a hyperplane. In increasing parameter order the signs of $D$ on the vertices must change at least four times. Otherwise a polynomial of degree at most three with the same signs, formed using one root in each sign-change gap, would produce a linear functional strictly positive on $U$, contrary to $0$ interior. There are exactly four changes because $D$ is quartic. Any three consecutive equal signs give a contradiction. An affine form strictly negative at the middle vertex and strictly positive at all others exists by extremality, yet its numerator of degree at most four would have six sign changes. The five constant-sign runs therefore contain at most ten vertices altogether. This contradicts cubic dependence. Indeed, from any target vertex at most nine remaining difference vectors can be partitioned into three independent sets by the same line and plane caps and the Rado–Horn theorem, giving a cubic separator. This proves the claim.

## A simultaneous lift of the two-dimensional quotient

For each maximal marked face choose one interior lattice site $q_F$ and set $s_F=[e(q_F)]\in S$, necessarily nonzero. Include any other private site in the following construction as well.

There exists a linear section $T:S\to\operatorname{Sym}^4 V$ such that for every private $q$ on $F$,
$$
 T([e(q)])= e(q)+\sum_{x\in U_F} c_x e(x).
$$

Indeed, start with any section and write its value on each private site as that site's tensor plus a linear combination of $e(X)$. Fix a vertex $x$. The coefficients at $x$ assigned to private sites on faces omitting $x$ are compatible with a linear functional on $S$. Any dependence among their classes is generated by dependencies on at most three elements, by eliminating against a basis of at most two, and the latter all localize away from $x$. Extend the functional arbitrarily to all of $S$ and subtract it times $e(x)$ from the section. The adjustments at different vertices are independent.

Normalize a rational supporting form $f_F$ exposing $F$ to take value one at a fixed rational interior point of $P$. Each $f_F$ is a vertex of $H=\operatorname{conv}\{f_F\}$, exposed by $q_F$. For any $x\in P$, $I(x)$ is the vertex set of a face of $H$, possibly empty or all of $H$. Group the faces by the lines $\mathbb Q s_F$, called their tags here. Each $f_F$ kills $T(s_F)$ by contraction. Whenever the tags of $F,G$ differ, $f_F f_G$ kills the entire image of $T$ by contraction. A face with two private sites has $f_F$ killing the entire image already.

### A restriction on annihilating forms

Let $K_F=\{f\in V^*:f T(s_F)=0\}$, where the notation means contraction. **If $\dim K_F\ge3$, all terms with nonzero coefficient in the lifted expression of $T(s_F)$ lie in $K_F^\perp$.** In particular no form exposing another maximal marked face can be in $K_F$.

To prove this, suppose first that $f\in K_F$ is nonzero at $q_F$. Contract the expression to get a cubic dependence expressing $e_3(q_F)$ in terms of cubic evaluations at the vertices with nonzero coefficients. These vertices must span affine dimension four, by cubic separation in every lower rank and the linear equations of their affine span. The claim on interior cubic separation proved above shows that the vertices of $F$ are cubically independent. Thus cubic relations on those vertices plus $q_F$ have dimension one. The linear map from $K_F$ to that relation space, obtained by multiplying the coefficients by the values of a form, has kernel of dimension at most one since the homogenized support spans five dimensions. This contradicts $\dim K_F\ge3$.

Hence every $f\in K_F$ vanishes at $q_F$. If the resulting cubic relation on $U_F$ were nonzero for any such $f$, it would have full support. Then $F$ has dimension four, its homogenized support spans five dimensions, and the relation space on $U_F$ has dimension one. Again $\dim K_F\le2$. Thus all these relations are zero as asserted.

Consequently each tag occurs on at most two faces, since three normalized exposed vertices are linearly independent, and the form of a second face does not vanish on the first interior marker. Likewise at most two faces have two private sites, since their forms annihilate the whole pencil. In particular there are at least two tags.

The dimension of $H$ must be at least three. Otherwise it is a polygon since $M\ge9$. Outside the common intersection of all the marked faces, every nonempty incidence is then a vertex or an edge of the polygon. In a repeated color with all degrees two, a pairwise intersecting family of edges consists of at most two neighboring edges. Each occurs at most twice, and only one of them can occur twice. Degree-one classes obey the same bound of three. The common intersection has at most four vertices by the rank-two flat cap. Therefore $N\le3(32-M)+4<124$.

## Normal span four is impossible

Suppose $H$ has dimension three. Omit the vertices common to all marked faces, at most two since four independent forms vanish there. In each remaining color, call the vertices of degree at least three high. They have incidence sets equal to the vertex sets of facets of $H$. A given facet labels at most four such vertices in total, since its normals span three dimensions. Euler's formula gives at most $2M-4$ facets, so there are at most $8M-16$ high vertices.

First take any repeated color consisting only of high vertices. Its distinct facets are pairwise intersecting. At most four of these meet at any vertex $u$ of $H$. In fact, among $t$ selected facets at $u$, each shares an edge at $u$ with at most two others. All the other contacts with that facet produce distinct private midpoint sites on the carrier indexed by $u$, so $t\le5$. If $t=5$, each selected facet must have both its neighbors among the five. The non-neighbor pairs form an odd cycle, which cannot split into two matchings as required by the two private midpoint sites.

There are at most six distinct facets in the class. Draw the clique of these $s$ facets on the sphere, placing a node in each facet and routing each edge via some common vertex of the two facets. Such a drawing has at most one crossing per vertex incident with four selected facets. Indeed, at a common vertex, draw the local subgraph of $K_t$ inside a small disk with its $t$ attachment points in cyclic order, and separate the parallel lanes in each incident sector. The bipartite planar graph of $s$ facet nodes and the $b$ four-contact vertices has $4b$ edges, so $4b\le2(s+b)-4$ for $s\ge3$. By removing one edge per crossing we obtain $\binom{s}{2}\le3s-6+b\le4s-8$, excluding $s\ge7$.

If a facet label has multiplicity at least three, there can be no other facet in this color, by fixing a vertex on the other facet and counting its distinct midpoints. Two different facets cannot both have multiplicity two by the sumset bound. Thus the color has at most seven vertices. Moreover if there are more than six, a duplicated facet must meet each of five other facets at a vertex, never an edge by the exact pair bound. These five contacts use distinct vertices of $H$, since a second facet at the same vertex gives at least three mixed midpoints with the duplicate. All five contacts correspond to carriers with two private sites.

Since at most two carriers have two private sites, the maximum color size after the omission is six. This forces $M\le11$. Size six requires six high vertices since a degree-two vertex permits at most five, and size five requires at least one high vertex by the degree count. Therefore in a restricted class of size $n$ there are at least $5n-24$ high vertices. The singleton colors may be paired when accounting for reserves because a pair of singletons needs no high vertices under this estimate. Consequently
$$
  8M-16\ge 5\cdot122-24(32-M),
$$
forcing $M\le8$, a contradiction.

## Normal spans five and six

Let $L=\langle f_F\rangle\subset V^*$, $a=\dim L\in\{5,6\}$, $A=L^\perp$ and
$$
  K=\{f\in L: f T(s)\in\operatorname{Sym}^3 A\text{ for every }s\in S\},\qquad k=\dim K.
$$
This condition is equivalent to $g f T(s)=0$ for all $g\in L$ and $s\in S$, as seen in a basis adapted to $A$. **The spans of distinct tag groups are independent modulo $K$.** Indeed suppose a sum of forms $f_i$ from the different tag spans belongs to $K$. Contract by any form from one tag. All terms except that tag's term vanish by the mixed contraction identity, so this term also vanishes. Applying this to every tag gives $f_i\in K$ for every $i$. Hence at most $a-k$ tag groups have normals outside $K$. Every group has at most two faces. When $k=0$ the number of normals is at most $a$, since any two distinct normals in a group are independent.

If $a=5$ and $k\ge3$, choose a normal $f_F$ outside $K$ if one exists. The map $f\mapsto f T(s_F)$ on $K$ has image of dimension at most one. Consequently $K_F$ contains $f_F$ and at least two independent forms of $K$. The lifted expression is supported in $K_F^\perp$ of dimension at most three, hence on an affine plane with at most four original vertices. No normal $f_G$ can belong to $K$. Otherwise $f_G T(s_F)$ would be a multiple of $z^{\otimes3}$ for $z$ spanning $A$, yet its expression contains the cubic evaluation at $q_F$ with nonzero coefficient and at most four original vertices. A cubic separates this evaluation even after adjoining $z$. To see it, project the homogenized vertices and $z$ modulo $\bar q_F$. All are nonzero in this quotient since $f_G(\bar q_F)>0$ and $f_G(z)=0$. A line in the quotient contains at most two projected vertices counted with multiplicity by the affine line bound, and possibly $z$. There are at most five vectors. The Rado–Horn theorem partitions them into three independent sets, giving the cubic separator. Thus no $f_G$ belongs to $K$ and $M\le2(5-k)\le4$.

For this argument, if $K=L$ so that no $f_F$ outside $K$ exists, we still have $\dim K_F\ge4$ for every $F$ by the same one-dimensional image bound. Use any two distinct faces in the preceding cubic separation argument, again a contradiction. In the remaining cases $a=5$, $k=1$ permits at most one normalized normal in $K$. If such a normal occurs, no tag with one-dimensional image modulo $K$ can have two normals outside $K$, as this would give three normalized normals in a two-dimensional space. Each group then contributes at most its quotient dimension in normals outside $K$. Thus $M\le5$ in that case and otherwise $M\le8$. When $k=2$ at most two normals lie in $K$, giving $M\le2+2\cdot3=8$. These all contradict $M\ge9$.

If $a=6$ then $A=0$ and $K$ annihilates the whole pencil. Here $k\ge3$ is impossible. For any $F$ we would have $\dim K_F\ge3$, so $q_F\in K^\perp$. If a normal belongs to $K$ this contradicts exposure at another marker. Otherwise two normals of a common tag are impossible by the restriction on $K_F$, and $M\le6-k$. Likewise $k=2$ gives $\dim K_F\ge3$ for every normal outside $K$, with at least one such normal, and gives the same contradiction. For $k=1$ with a normalized normal in $K$, the collinearity argument from span five gives $M\le6$. Thus only $k=1$ with no normalized normal in $K$ remains. There are at most $2(6-1)=10$ faces and every face has exactly one private site. In particular each of those $M$ markers uses an empty parity color.

In this final case each parity class of size $n$ has degree sum at least $4n-7$. For $n\ge5$ every vertex has degree at least three, since an incident pair of carriers gives at most three possible distinct midpoints, and a single carrier gives only one. Consider the degree-three vertices. If their carrier triples are all distinct, fix one. Each other meets this triple in a proper nonempty subset, each allowing only one midpoint site. There are six such subsets, so at most seven degree-three vertices. If two triples agree there is no distinct third pattern by the same midpoint bound. Their three normals are independent, so there are at most four vertices in that intersection. This proves the degree estimate for $n\ge5$. At $n=4$ at least one vertex has degree at least three. Indeed, four degree-two vertices with distinct patterns cannot form a triangle, and a star with three distinct patterns would give two distinct private sites. If two patterns agree, no distinct pattern is possible, and three copies are excluded by the pair bound. At $n=3$ each degree is at least two, and the cases $n\le2$ are immediate.

Summing yields
$$
  32M\ge D\ge4\cdot124-7(32-M)=272+7M,
$$
forcing $M\ge11$. This contradiction eliminates the last case.

Subject to the cited inputs and independent validation of the argument, this gives $42\le L(5)\le123$. It does not settle the exact maximum.
