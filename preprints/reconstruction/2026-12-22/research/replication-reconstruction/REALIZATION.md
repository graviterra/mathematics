# Which closures can be represented on infinite sets?

**Graviterra** · Independent composition

[Finite classification](THEOREM.md) · [Copy bounds](BOUNDS.md)

A finite convex geometry always admits a representation. For arbitrary sets there is a useful replacement for the finite classification. It compares a point with one probability distribution over alternatives. The comparison has to work simultaneously for every test.

## 1. A cone on signed measures

Suppose each individual test score is bounded above on the universe $X$. An impossible outcome may score $-\infty$. Assume $C(\varnothing)=\varnothing$.

Let $E$ be the vector space of bounded finitely additive signed measures of finite total variation on **all** subsets of $X$. Equivalently, use the continuous dual of the bounded real functions $\ell^\infty(X)$. The equivalence follows by evaluating functionals on indicators and approximating bounded functions uniformly by simple functions. Give $E$ the topology of evaluation against bounded real functions, also called the weak-star topology.

Write $\delta_x$ for point mass and $\Delta(A)$ for all finitely additive probabilities with mass one on $A$. This is a compact convex set. Indeed it is the closed set of positive normalized functionals with the specified value on $\mathbf1_A$ inside the product of intervals $[-\|f\|_\infty,\|f\|_\infty]$ indexed by bounded functions $f$. The set is empty for $A=\varnothing$.

**Theorem.** A closure $C$ arises from the [independent tests and supremum rule](THEOREM.md#1-what-independent-composition-means-here) with each score bounded above if and only if there is one weak-star closed convex cone $K$ of mass-zero signed measures such that for every $A\subseteq X$,
$$
 \boxed{\displaystyle x\in C(A)\quad\Longleftrightarrow\quad
 \delta_x-p\in K\quad\text{for some }p\in\Delta(A).}
 \tag{1}
$$
For finite $A$ this is an ordinary probability vector. One can require that no difference $\delta_x-\delta_y$ between distinct points belongs to both $K$ and $-K$ exactly when the singleton closures are distinct.

The cone can be viewed as a comparison rule on lotteries. It is closed under addition, nonnegative rescaling and limits. The same rule must realize all the required point-versus-lottery comparisons at once.

### Removing impossible outcomes

The scores may originally take value $-\infty$. Set $r_t(x)=\exp(s_t(x))$ with $\exp(-\infty)=0$. These are ordinary nonnegative real functions, multiplicative under concatenation. Replacing the test collection by all **finite sums** of the $r_t$ with nonnegative real coefficients preserves the full closure. This replacement concerns the limit, and need not preserve the cost of discovery.

Indeed, let $x$ be hidden by nonempty $A$ in the original model and put $P=\sum_{i=1}^h c_i r_{t_i}$ with $c_i\ge0$. If $M=\sup_A P$ is infinite the desired inequality is automatic. Otherwise expand $P(x)^n$. Each grouped multinomial term is a nonnegative constant times one product test. Its value at $x$ is at most its supremum over $A$, hence at most $M^n$ since all terms are nonnegative. There are at most $(n+1)^h$ terms, so
$$
 P(x)^n\le(n+1)^h M^n.
$$
Take roots and pass to the limit. Conversely the individual $r_t$ preserve every strict separation. The empty set is handled separately by the empty-set convention. Concatenation in the replacement experiment is addition, with the $r_t$ available as primitive scores. One may use integer combinations alone and obtain the real comparisons by approximation for bounded tests. The construction with arbitrary coefficients also works when bounds on the scores are absent.

### Proof of (1)

Let $r_t$ be the preceding bounded nonnegative functions. Put
$$
 K=\{\nu:\nu(X)=0,\ \langle r_t,\nu\rangle\le0\ \text{for all }t\}.
$$
If $\delta_x-p\in K$, then $r_t(x)\le\langle r_t,p\rangle\le\sup_A r_t$ on every test, so $x$ is hidden.

Conversely suppose $x$ is hidden by nonempty $A$. Given $h$ of the functions $r_{t_i}$, their simultaneous values on $x$ lie in the closed downward convex hull of their value vectors on $A$. Otherwise finite-dimensional separation gives a nonnegative linear combination strictly larger at $x$ than its supremum on $A$, contrary to the argument above. Consequently for every $\epsilon>0$ there is an ordinary finitely supported probability $p$ on $A$ with
$$
 \langle r_{t_i},p\rangle\ge r_{t_i}(x)-\epsilon\qquad(1\le i\le h).
$$
Compactness of $\Delta(A)$ gives one finitely additive $p$ satisfying all inequalities exactly, by the finite intersection property. This proves necessity.

For sufficiency take as scores **all** bounded functions $f$ with $\langle f,\nu\rangle\le0$ for every $\nu\in K$. These scores are closed under addition. Use words in these functions, or just their sums. Every point on the right of (1) is hidden. If the right side fails and $A$ is nonempty, $\delta_x$ is outside the closed convex set $\Delta(A)+K$, closed because $\Delta(A)$ is compact and $K$ closed. Separation gives a continuous linear functional strictly larger at $\delta_x$ than its supremum on this set. Equivalently choose a finite-coordinate neighborhood separating the point from the set, then apply ordinary separation to the closure of the finite-coordinate projection. The resulting functional is evaluation at a bounded function $f$. Its upper bound on every translate of the cone implies $\langle f,\nu\rangle\le0$ on $K$, so $f$ is an allowed test strictly separating $x$ from $A$. Constants deal with the empty family. Finally $\delta_x-\delta_y\in K$ means $x\in C(\{y\})$, giving the singleton assertion.

The use of finitely additive probabilities in this theorem can matter. On $X=[0,1]$ with additive scores $s_n(x)=nx$, the point 1 is hidden by $[0,1)$. No countably additive probability supported there can give the score $r_1=e^x$ its supremum $e$. No issue of this kind occurs on finite reference families.

## 2. Unbounded scores and an elementary representation

There is also an exact criterion without boundedness, with the suprema of infinite families interpreted in the extended reals. It uses an embedding in a product of lines in place of a cone on measures.

**Theorem.** There exist independent tests realizing $C$ if and only if there is a map $\Phi:X\to\mathbb R^I$ for an index set $I$ such that
$$
 C(A)=\Phi^{-1}\!\left(
 \overline{\operatorname{conv}(\Phi(A))-\mathbb R_{\ge0}^I}
 \right)\qquad\text{for every }A\subseteq X.
 \tag{2}
$$
The closure on the right is in the product topology, and the map is injective for distinguishable profiles. For bounded-above experiments one can take $\Phi$ in the unit cube. Conversely a cube representation yields a bounded-above experiment.

To prove necessity, take $\Phi=(r_t)_t$ as above. A violation of the right side projects to a violation on finitely many coordinates. There finite-dimensional separation gives a nonnegative linear combination contradicting the multinomial argument. Conversely the right side implies each original test inequality by projection. For bounded-above scores scale each nonzero coordinate by a positive constant into $[0,1]$. To realize any given representation, take the coordinates as primitive additive tests and use every word if the values are bounded. A separating nonnegative real normal in finitely many coordinates can then be approximated by rational normals. For unbounded arbitrary $\Phi$ include all finite nonnegative **real** linear combinations as primitive tests. Then finite-dimensional separation suffices directly.

For finite $A$ the hull on the right in (2) is already closed, since the finite convex hull is compact. In this case hidden points are exactly those dominated on every coordinate by a **single probability vector** on $A$. If the initial scores were finite real numbers one can simply use their own profiles instead of exponentiating for finite families. A strict separator on finitely many coordinates can be approximated rationally on the finitely many values in question and realized by concatenation.

## 3. Why anti-exchange alone stops being sufficient

Consider the set of all countable ordinals, ordered as usual. Take ordinary order-convex closure, the union of intervals between pairs of supplied points. This is a closure operator with empty set closed. It satisfies anti-exchange. A point outside an interval can only enlarge it in one direction, and two points on the same side cannot each be strictly farther than the other. Every implication has a witness of at most two points.

Suppose it came from real additive scores, allowing impossible events. By the preceding replacement argument we can work with finite real scores. Since $1$ is not hidden by $\{0\}$, some score $f$ has $f(1)>f(0)$. For any $0<\beta<\gamma$ with $f(\beta)>f(0)$ we must have $f(\gamma)>f(\beta)$. Indeed, if $f(\gamma)\le f(\beta)$, choose a score $g$ with $g(\beta)>g(\gamma)$ by singleton separation. For large $k$, $kf+g$ strictly separates $\beta$ from both $0$ and $\gamma$, contradicting interval closure.

Taking $\beta=1$ first and then arbitrary $\beta>1$ forces an uncountable strictly increasing sequence in $\mathbb R$. Choosing a rational number in each successive gap is impossible. Thus even a finitary anti-exchange closure can fail the representation on an infinite universe. This is consistent with the compatible-order theorem for [algebraic convex geometries](https://arxiv.org/abs/1406.3721), which concerns orders. [Infinite generators](INFINITE.md) gives a stronger countable obstruction.

## 4. Why bounds on infinite-family scores matter

With unbounded suprema anti-exchange itself can fail on infinite families. In the two-coordinate word model take $A=\{(n,0):n\ge1\}$ and $x=(0,1), y=(1,1)$. Every word using the first coordinate has infinite supremum on $A$. On every other nonempty word $x$ and $y$ tie strictly above $A$. They remain distinguishable individually, but either hides the other once $A$ is present. This exception leaves the finite-generator theorem intact.
