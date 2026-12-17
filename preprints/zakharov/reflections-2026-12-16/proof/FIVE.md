# Five sites or a line at quartic quotient dimension four

**Written result, 16 December 2026.** In the five-dimensional argument at 122 old vertices, fix an ordered pair of distinct carriers A, B. Gather **all** nonvertex lattice sites with exact pattern A or AB. Denote this combined family by Q. The same argument applies to the full private family on A alone.

* If Q has at least six members, either all are on a line containing at least one old vertex, or all but one are on a chord between two old vertices.
* If Q has five members, either all are collinear on a line containing an old vertex, four are on an old chord, or every four are affinely independent. In the last case either all five are affinely independent or they span a three-flat containing no old vertex of A.
* If the exact AB family is noncollinear and has at least four members, it is an affinely independent tetrahedron, and each of A and B has exactly one private site. If at least four exact AB sites are collinear, they are on an old chord and there is just one private site on each carrier.

These are necessary conditions. They do not exclude 122 vertices. The rational normal curve argument in Section 4 is the step that excludes six sites in affine general position. Lean verifies [the sign bound in Section 5](../lean/TetraStereo/Combinatorics/TernaryCurve.lean). The rest is a written proof.

## 1. Local hypotheses and the dimension count

Use the inputs of the weighted argument, in particular the boundary supplement and four-site interpolation in [incidence-next.md](../nextphase/note/incidence-next.md), and the one- and two-carrier localization described in [stronger-weights.md](weighted/stronger-weights.md), Section 2. For clarity the following are the precise inputs used below.

Write $e_j(x)=\bar x^{\otimes j}$ for evaluation through degree $j$, using the homogenization $\bar x=(1,x)$. The old vertices X form a unit configuration. This means no subset of at least two points has a strictly positive rational average equal to an integral affine combination of that same subset. The latter may have negative coefficients. We use the following facts about unit sets.

1. A line has at most two old vertices and a plane at most four. In affine dimension $r$ the degree-$r$ rows are independent. For $r\ge1$ a nonzero relation through degree $r-1$ has full support, so the space of such relations has dimension at most one.
2. For a rank-four old set with a cubic relation, every rational nonvertex of its hull admits a cubic vanishing on all its old vertices and nonzero at that point. This includes boundary points by the boundary supplement.
3. On a unit set of affine dimension at most four, adjoining up to four distinct rational nonvertices of the hull preserves quartic independence except for four on an old chord.

Let $U=X\cap A$. Then $\dim\operatorname{aff} U\le4$, and Q lies in its hull. Any positive average of points of $U\cup Q$ involving at least one point of Q belongs to Q **if it is a lattice point**. Indeed it is a nonvertex, and the intersection of the participating carrier patterns contains A and is contained in A or AB. This is why the argument uses the entire combined family. For private sites alone the same closure holds with pattern A.

The local rank condition we need is

$$
 \operatorname{rank} e_4(U\cup Q)-\operatorname{rank} e_4(U)\le4. \tag{1}
$$

At 122 vertices the ambient quartic quotient has dimension $\binom{9}{4}-122=4$ by quartic independence of X. By the localization input, a quartic relation on X and these sites uses old vertices only on A or B. If there are no exact pair sites use one-carrier localization. Otherwise contract by the exposing form of A. This leaves a cubic relation on the old vertices of B with zero coefficients throughout the nonempty old intersection of A and B. Independence below dimension four and full support in dimension four force all coefficients outside A to vanish. Thus the local and ambient ranks added by Q agree, giving (1). No simultaneous lift is required.

The remaining proof works for **any** closed family Q as above satisfying (1), even if the global quotient has higher dimension. In particular at 121 vertices the global quotient can have dimension five, and one must establish (1) separately before applying this argument.

## 2. Five sites in a proper subspace

First consider a quartic relation supported in affine dimension at most three on some old points and at most five new sites. We claim a line has at least six support points. Discard zero coefficients and let the old and new support counts be $m,k$. The evaluations of quadratics are totally isotropic for the nondegenerate diagonal form given by the relation coefficients, since products of quadratics have degree at most four. The quadratic rank is at least $m-1$ by input 1. Consequently

$$
 2(m-1)\le m+k,\qquad m+k\le2k+2\le12.
$$

If no line has six support points, fix a target support point and project the other homogenized vectors modulo its span. Every subspace of dimension one, two or three contains at most 4, 8 or 11 vectors respectively. The middle bound uses at most four old and five new points on a plane including the target. By the Rado–Horn independent-set partition criterion these vectors split into four independent groups. For each group some linear form vanishes on its original vectors and is nonzero at the target. Their product contradicts the relation. This is the three-flat argument of the weighted note.

Now take any five members F of Q. By (1) they give a nonzero quartic relation on $U\cup F$. Suppose their affine span J has dimension at most three. Call a relation localized to J if every nonzero old term is in J. The preceding paragraph applies to such a relation.

Contract the relation by any affine form vanishing on J. The result is a cubic relation on U. If U is cubically independent, localization to J follows. If not, U spans dimension four. For $\dim J\le2$, a nonzero contraction would force every old coefficient to be nonzero by full support. Multiplying forms vanishing on J by these old coefficients would inject a space of dimension at least two into a cubic relation space of dimension one, impossible. For $\dim J=3$, a nonzero contraction implies that J contains no old point of U.

There is another useful test. If no four sites of F are on an old chord, all five coefficients of the relation are nonzero by input 3. If an affine form separates one site of F from the other four, multiplying that selector by the cubic separator of input 2 contradicts the relation when U has a cubic dependence. Thus a selector in this situation forces cubic independence of U.

Here are the consequences.

* Five collinear sites require at least one old point on their line. Four collinear sites together with one off the line require two old points on the line. Both follow from localization and the six-point line test. A line through two old vertices meets their hull only in the chord, by extremality.
* Exactly three collinear sites in a five-site family with no four collinear are impossible. If the span has dimension three, either off-line site has an affine selector. In dimension at most two localization holds directly. In either case a six-point line is impossible.
* If there are no three collinear, the only possibility besides five affinely independent sites is a three-flat J with no old point. Indeed any localized relation is impossible, so a nonzero contraction is required. Every four sites must be affinely independent, since otherwise the fifth has an affine selector.

If four or more sites of Q lie on one line, there cannot be two off it. Choose three on the line and those two off it to contradict the second bullet. This proves the claimed line alternatives, and proves the five-site assertion.

## 3. Six sites and affine dependencies

Assume now that Q has at least six members and no four on a line. There are no collinear triples by Section 2. If any five are affinely independent then the selector test gives cubic independence on U. Hence every five are affinely independent, since otherwise localization to their span gives an impossible six-point line.

If no five are affinely independent then Q spans at most three dimensions. Section 2 forces its span J to have dimension three and to contain no old vertices of U. Choose six sites there. Their quartic relation space with U has dimension at least two by (1). Contract by an equation of J in the four-dimensional span of U. Since the cubic relation space on U has dimension at most one, a nonzero linear combination of the quartic relations contracts to zero. No old term survives in the original combination since J contains no old point. This leaves a quartic relation on just six sites, impossible. To separate any one, kill two others by one affine factor missing the target and use three further factors for the rest.

It remains to exclude the case where every five are affinely independent.

## 4. Six generic sites force a rational normal quartic

Fix six sites $q_1,\ldots,q_6$. U is cubically independent. The six sites add exactly four quartic dimensions by (1) and input 3. Choose a basis of the two-dimensional space of quartic relations on these sites and U. Let $h_z\in\mathbb Q^2$ record the two coefficients at each point z. Write $h_i=h_{q_i}$, and put $H=\{x\in U:h_x\ne0\}$. Every pair among the six $h_i$ is independent. Otherwise some nonzero relation would omit both sites and violate input 3.

Each $e_3(q_i)$ belongs to the span of $e_3(H)$. Indeed choose a relation omitting a different new site. Every other new coefficient is nonzero. Contract by the affine selector of $q_i$ among those five. Write the resulting cubic representation coefficients as $\beta_{xi}$, indexed by $x\in H$.

Work temporarily in homogeneous coordinates and allow an invertible common change of coordinates and independent rescaling of the point vectors. Independence and relation supports are unchanged, with relation coefficients and cubic representations rescaled accordingly. Arrange the first five vectors as the standard basis and the sixth as the all-ones vector. This is possible since every five are independent. Substituting the cubic representations into both quartic relations, viewed in the tensor product of the vector space and its third symmetric power, gives at each old point x

$$
 x_i h_x=-\beta_{xi}h_i-\beta_{x6}h_6,\qquad 1\le i\le5. \tag{2}
$$

Here $x_i$ denotes the normalized homogeneous coordinate, and we used cubic independence on H. If $\beta_{x6}=0$, every nonzero coordinate would require $h_x$ proportional to its corresponding $h_i$. At most one coordinate could be nonzero, making x one of the new sites. Thus $\beta_{x6}\ne0$. Write $[v,w]$ for the determinant of two columns. Taking the determinant of (2) with $h_i$ gives

$$
 x_i[h_x,h_i]=-\beta_{x6}[h_6,h_i]\ne0.
$$

In particular $h_x$ is not proportional to $h_6$ either, since that would make all coordinates of x equal. The old support and all six new sites lie on the projective curve with coordinates

$$
 Z_i(t)=[h_6,h_i]\prod_{j\ne i,\ 1\le j\le5}[t,h_j],\qquad t\in\mathbb P^1.
$$

At the first five parameters these forms give the coordinate points, so they are a basis of the binary quartics. At the sixth they give the all-ones point. This is a rational normal quartic. Undo the projective normalization from now on, retaining the original affine chart and its original notion of convexity.

On distinct points of this curve the degree-j rank is the smaller of their number and $4j+1$. Products of j binary quartics span every binary form of degree $4j$ by factoring monomials, and univariate interpolation applies after moving the parameter at infinity away from the finite list. Hence $|H|\le13$ by cubic independence. A quartic relation omitting the sixth site uses at most $|H|+5$ points, so $|H|+5\ge18$. Thus $|H|=13$.

The same curve contains **all** of Q. For any further site q repeat the six-site argument with the first five fixed and q in place of the sixth. The relation on U and the fixed five sites is unique up to scaling, since those sites add exactly four quartic dimensions. It already uses all thirteen members of H by the degree-four rank just proved. Hence the new thirteen-point old support is exactly H. In particular $e_3(q)$ is in the span of the cubic rows on H. Every quadratic vanishing on H therefore vanishes at q. Such quadratics cut out our original curve. In monomial coordinates $(s^4,s^3t,s^2t^2,st^3,t^4)$, the two-by-two minors of the matrix with rows $(Z_0,Z_1,Z_2,Z_3)$ and $(Z_1,Z_2,Z_3,Z_4)$ vanish on H. If $Z_0\ne0$ they force successive coordinates into a geometric progression, and if $Z_0=0$ they force the last coordinate point.

## 5. Thirteen old vertices make all the curve points extreme

Order the finitely many parameters of $H\cup Q$ in a real parameter chart avoiding infinity. In the original affine chart the coordinates have a common denominator D of degree at most four, nonzero at every parameter in the list. Every affine functional evaluates to a polynomial of degree at most four divided by D, and every such numerator occurs. Write the signs of D in parameter order.

A point is an exposed vertex of this finite set exactly when flipping its one sign leaves at most four sign changes. Necessity follows from the root bound for a separating numerator. For sufficiency put one simple root in each gap with a sign change and choose the global sign appropriately.

If any point were not extreme, the unflipped list would have at least three changes, since one flip adds at most two. It has at most four. In either case an old point cannot be strictly inside a constant-sign run, as its flip would add two changes. With three changes the four runs therefore contain at most eight old points in total. With four changes the outermost runs each contain at most one old point, since a flip at an endpoint of a nonsingleton outer run would add one change. This again gives at most eight. All thirteen old points are exposed since they are vertices of the original hull. The contradiction shows that every point of $H\cup Q$ is extreme.

It follows that $H\cup Q$ itself is unit. A forbidden equality using only H would violate the original unit property. One involving any new site would be a lattice point by its signed expression, and would belong to Q by closure. It cannot be an extreme point by its strictly positive expression on at least two distinct points. But this unit set of affine dimension four has at least nineteen points and cubic rank only thirteen. This contradicts input 1 and completes the proof.

## 6. Exact pairs and binary capacity

There is always a private marker on each carrier. If four chosen exact AB sites are not all collinear, add a private marker of A. No four of these five lie on one line because the exposing form of B vanishes at all four pair sites and is nonzero at the marker. That same form is a selector. Section 2 forces the five to be affinely independent, so the four pair sites span a three-flat. There cannot be any sixth site in the combined family. Indeed either of the line alternatives for six or more would put at least four of the chosen five on a line. Interchange A and B to obtain the assertion for both carriers. If four pair sites are collinear, every private marker lies off that line. The line alternatives give an old chord and only one private marker on each side.

There is also a useful count when the private family on A alone has five members with no four collinear. Their binary colors are all distinct, since a same-color midpoint would give a collinear triple. Every old vertex of any of these colors equals $2q_i-q_j$ for different private sites, by taking its midpoint with the matching site. In the three-flat alternative no old vertex lies there, giving zero matching vertices. In the affinely independent case there are **at most twelve** matching old vertices. To see this, let $w_{ij}\in\{0,1,2\}$ count old extensions on each unordered pair. The extensions are distinct by affine independence. Each of the ten triangles has edge weight at most four by the plane cap. Each pair occurs three times, so the total is at most thirteen. Equality would give nine triangles of weight four and one of weight three. Write the latter as 123, with remaining indices 4 and 5. Comparing triangles ij4 and ij5 for all pairs in 123 shows that the three differences $w_{i4}-w_{i5}$ have pairwise sum zero, so each is zero. The triangles i45 now give a common value for all $w_{i4}$, making all three edges of 123 even, impossible.

## 7. An off-line site cannot create a trisection conflict

Suppose at least four sites lie on the chord between old vertices v and w and there is exactly one further site q. In the saturated planar lattice through $v,w,q$ put the chord on the horizontal axis with primitive length $l\ge5$, and take the height of q to be positive. This height is one. If it were at least two, the open section at height one of the triangle with vertices $v,w,q$ would have length at least $l/2>2$. At least two lattice sites in that section would belong to Q by closure, contradicting uniqueness off the line.

Let r be any of the chord sites. Then $y=2q-r$ cannot belong to the old hull. Otherwise y has height two, and the triangle with vertices $v,w,y$ gives the same two strict lattice points at height one. This time use the carrier intersection rule. All its relative-interior points have the same pattern as q, since $q=(r+y)/2$ with r strictly between v and w. Thus both points again belong to Q. In particular q and r cannot be the two ordinary trisections of a segment in the hull, since one endpoint would be y. In a split count this removes all conflicts between the off-line site and the line.

## 8. Scope and a necessary correction

The all-collinear alternative cannot in general be strengthened to require two old points on the line using these local hypotheses alone. For example take the three old vertices $(0,0),(1,h),(-1,h)$ with integral $h\ge6$. They are affinely independent and hence unit. All lattice nonvertices are $(0,j)$ for $1\le j\le h$. Their line contains just the old origin, and adding the sites raises quartic rank by at most four. This example explains the distinction between a line and an old chord in the theorem.

The [combined argument](BOUND121.md) gives separate estimates for the five-site alternative and the noncollinear pair alternative. The argument supplies neither a full size-or-chord hypothesis nor an unconditional new numerical upper bound.
