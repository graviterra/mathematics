# Exactly when a finite prefix suffices

**Graviterra** · Independent composition

[General theorem](THEOREM.md) · [Short certificates](CERTIFICATES.md) · [The effect of one spare profile](DECODER.md) · [Flag spectra](SPECTRA.md) · [Three levels and exponential delay](CHANNELS.md)

There are two ways a finite experiment can be fooled. An outsider can be added without being detected. Or a required member can be replaced by alternatives already hidden at every degree. They have different tests and can require different numbers of copies.

## 1. General criterion

Use the notation of the [maximum-score model](THEOREM.md#1-what-independent-composition-means-here). Fix a finite nonempty reference $A$ and write $D=C(A)$. A prefix **determines the closure** if every competitor producing its observations produces all the observations. This allows redundant generators. To recover an original list exactly one must also have uniqueness at full information.

**Finite competitors.** The prefix through $N$ determines the closure among all finite competitors exactly when both conditions hold.

1. $C_N(A)=D$.
2. For every member $a$ of the irredundant basis $B(A)$, no finite subset of $D\setminus\{a\}$ meets every set
$$
 F_t=\{x\in D:s_t(x)=H_A(t)\},\qquad |t|\le N,\ H_A(t)>-\infty.
$$

Indeed, if the first fails, add any point of $C_N(A)\setminus D$. If the first holds, a competing family must lie in $D$. A finite family there matches the prefix if and only if it meets each displayed set. It generates the whole closure if and only if it contains $B(A)$, by the unique finite basis theorem. This proves the criterion, including the case of no informative prefix tests.

If only finitely many distinct $F_t$ occur through $N$, the second condition says precisely that for each $a\in B(A)$ some $F_t$ is the singleton $\{a\}$. Otherwise choose a substitute from every face. With infinitely many probes at a fixed degree, replacing the finite hitting condition by this singleton condition would need justification.

**Arbitrary competitors with supremum data.** Keep condition 1. Replace condition 2 by the following. For each test $u$ and real $q<H_A(u)$, define
$$
 D_{u,q}=\{x\in D:s_u(x)\le q\}.
$$
For each such set some prefix test must have $H_{D_{u,q}}(t)<H_A(t)$. Indeed, any competitor matching the prefix but losing on $u$ lies inside one of these sets. Conversely any such set matching the prefix is itself a counterexample. Attainment of a supremum can supply extra information, as discussed in [the infinite case](INFINITE.md).

**The three regimes.** Let the least prefix satisfying the relevant conditions be $N(A)$, possibly infinite. A uniform bound on a class means $\sup_A N(A)<\infty$ for the specified size bound. Family-dependent recovery means each $N(A)$ is finite but these values are unbounded. In the third regime some fixed $A$ has $N(A)=\infty$. The next theorem computes this number from geometry in a basic model.

## 2. Exact copy count from the facets and vertices

Take $d$ real primitive scores of cost one and all words in them. Thus alternatives are vectors in $\mathbb R^d$ and a word of counts $c\in\mathbb Z_{\ge0}^d\setminus\{0\}$ has score $c\cdot x$ and cost $\|c\|_1$. A finite nonempty reference $A$ has observations
$$
 h_A(c)=\max_{a\in A}c\cdot a.
$$
The competing points are unrestricted in $\mathbb R^d$. The all-degree closure is the full-dimensional polyhedron
$$
 P=\operatorname{conv}(A)-\mathbb R_{\ge0}^d.
$$
Indeed it is closed since the finite convex hull is compact. A point outside it is strictly separated by a nonnegative normal, since $P$ contains every downward ray from each point. The separation against finite $A$ persists under rational approximation, so an integer normal suffices. Conversely no word separates any point of $P$.

For a facet $F$ of $P$ define $f(F)$ as the sum of the coordinates of its primitive outward integer normal, or $+\infty$ if no such normal exists. For a vertex $v$ define
$$
 g(v)=\min\left\{\|c\|_1:c\in\mathbb Z_{>0}^d,\
 c\cdot v>c\cdot w\ \text{for every other vertex }w\right\}.
$$
These vertex costs are finite. A vertex has $d$ linearly independent tight facet normals. Their sum exposes it uniquely and is strictly positive in every coordinate. The finitely many strict comparisons persist under rational approximation.

**Theorem.** The least prefix excluding every outsider is $F_*=\max_F f(F)$. The least prefix determining the full closure is
$$
 \boxed{N(A)=\max\{F_*,\ \max_v g(v)\}.}
$$
This holds both for finite competitors and for arbitrary competitors observed by suprema. If $F_*<\infty$ then $F_*\le N(A)\le dF_*$.

**Facet proof.** Through $N$, the possible points are exactly
$$
 P_N=\bigcap_{0<\|c\|_1\le N,\ c\in\mathbb Z_{\ge0}^d}
 \{x:c\cdot x\le h_A(c)\}.
$$
All facet inequalities suffice by the half-space description of a polyhedron. Conversely if $P_N=P$, choose a point in the relative interior of a facet. Some prefix inequality is tight, since there are finitely many of them and the point is on the boundary. Its supporting plane must be the facet plane, because a small relative neighborhood within the facet lies in $P$. Thus the integer normal is parallel to the required ray and has cost at least its primitive cost.

**Vertex proof.** The vertices form the unique irredundant finite basis. To see this, each vertex lies in $A$ by the representation of $P$ and is indispensable by an exposing word. Conversely an indispensable member strictly wins some word among the finite family. Perturb its normal to be strictly positive, preserving the strict wins. Then it wins uniquely on $P$, hence is a vertex.

Once outsiders are excluded, a word isolates $v$ in $P$ exactly when it strictly beats every other vertex and all coordinates of its normal are positive. A zero coordinate would permit motion along a downward ray. If no prefix word isolates $v$, choose a substitute maximizer other than $v$ for each of the finitely many prefix normals. This finite family fails a later word exposing $v$.

Conversely, even an infinite competitor in $P$ matching the supremum of a word isolating $v$ must have $v$ in its ordinary closure. In fact a maximizing sequence converges to $v$. In the decomposition as a convex combination of vertices minus a nonnegative vector, the mass on all other vertices tends to zero by the strict gap, and the subtracted vector goes to zero by positivity. If this holds for every vertex, continuity gives all other suprema. Finally, when all facets have integer normals, the sum of $d$ independent tight primitive normals at a vertex is an exposing integer word of cost at most $d F_*$. A singleton attains this factor, since its coordinate bounds have cost one but its only vertex needs all $d$ coordinates.

## 3. All three regimes in a plane

For $A_\alpha=\{(1,0),(0,\alpha)\}$ with $\alpha>0$ the irredundant basis is the pair itself. The non-coordinate facet has normal $(\alpha,1)$. A positive count vector isolates the first vertex when $c_1>\alpha c_2$ and the second when $c_2>c_1/\alpha$.

| Parameter | Least prefix excluding additions | Least prefix determining the closure |
|---|---:|---:|
| $\alpha=p/q$ in lowest positive terms | $p+q$ | $\max\{p+q,\lfloor\alpha\rfloor+2,\lfloor 1/\alpha\rfloor+2\}$ |
| $\alpha=k$ a positive integer | $k+1$ | $k+2$ |
| $\alpha=\sqrt2$ | Infinite | Infinite |

Thus bounded positive integer parameters give uniform recovery. All positive integers give finite recovery at each reference with no uniform bound. For a fixed irrational parameter every finite prefix misses a possible addition. Indeed the midpoint of the two vertices lies strictly below **every** nonzero integer support bound since the two scores never tie. Add a sufficiently small positive multiple of $(1,1)$ to that midpoint. This moves outside $P$ while retaining all finitely many tested inequalities. Rational approximation eventually gives a separating word.

The rows concern recovery against unrestricted competitors. Restricting candidates to the same two-point template, for example, would give more information. The cost of a test is also essential. Allowing all nonnegative real directions as one-copy probes recovers these same polyhedra in degree one.

## 4. Restricted candidates and a local criterion

Let the candidate class now be $X\subseteq\mathbb R^d$. The same vertex proof bounds the cost of excluding substitutions by $\max_v g(v)$ once additions are settled, because the reference itself lies in $X$. Thus a finite prefix determines the closure exactly when
$$
 X\cap P_N=X\cap P\quad\text{for some }N.
$$
An irrational facet need not matter if $X$ never approaches it from outside.

Here is a local geometric test if $X$ is compact. For $x\in X\cap P$ let
$$
 I(x)=\{c\in\mathbb Z_{\ge0}^d\setminus\{0\}:c\cdot x=h_A(c)\}.
$$
A finite cutoff exists **if and only if** at each $x\in X\cap P$ there are finitely many normals $c_1,\ldots,c_s$ in $I(x)$ and a neighborhood $U$ of $x$ such that
$$
 y\in U\cap X,\qquad c_j\cdot(y-x)\le0\ \ (1\le j\le s)
 \quad\Longrightarrow\quad y\in P.
$$
An empty list is allowed. For necessity keep the tight prefix inequalities at $x$. All the others remain strict nearby. For sufficiency take a finite subcover of $X\cap P$. The remaining compact subset of $X$ lies outside $P$. Each of its points has a strictly separating integer direction on an open neighborhood. Another finite subcover finishes the proof.

In particular, if $I(x)$ is empty while exterior candidates converge to $x$, no finite cutoff exists. More generally, if exterior candidates approach $x$ with first-order displacement $t v+o(t)$ as $t\downarrow0$ and $c\cdot v<0$ for every $c\in I(x)$, no finite list of tight tests can exclude them. The [compact spectral example](SPECTRA.md#a-compact-class-with-a-fixed-pair-and-arbitrarily-late-disagreement) exploits this last mechanism.

For a uniform arithmetic bound let $A$ consist of integer vectors in a box of integer side length $\Delta\ge1$. A facet is spanned by differences of tied input vectors and negative coordinate axes tangent to the facet. Choose $d-1$ independent such vectors. Their signed maximal minors give a nonzero integer normal, each coordinate of absolute value at most $(d-1)!\Delta^{d-1}$ by determinant expansion. Therefore $F_*\le d!\Delta^{d-1}$ and $N(A)\le d\,d!\Delta^{d-1}$. Clearing a common denominator gives per-family finiteness for every rational reference. For restricted classes of weights and arbitrary orientations the corresponding criterion is in [Spectra](SPECTRA.md).
