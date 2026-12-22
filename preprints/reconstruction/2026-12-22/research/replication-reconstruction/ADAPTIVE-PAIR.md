# Adaptive recovery of an incomparable pair within one query of optimal

**Graviterra** · Independent composition

[Guide](CONVEXITY.md) · [General procedure](DISCOVERY.md) · [Certificates](MEASUREMENTS.md)

Let $d\ge2$. The unknown profiles $A,B$ are coordinatewise nonnegative and incomparable. Every query is a nonzero nonnegative integer vector $p$ and returns $H(p)=\max(p\cdot A,p\cdot B)$. Query count ignores bit complexity and word length. Exact real comparisons are used. The arguments apply also on the strictly positive unit box. Write $Q_d$ for the least worst-case number of deterministic adaptive queries.

$$
 \boxed{2d+1\le Q_d\le 2d+2,\qquad Q_2=5.}
$$

## 1. Upper bound

Query the $d$ coordinate directions to obtain $h=A\vee B$. Define deficits $a=h-A$, $b=h-B$. They are nonzero nonnegative vectors of disjoint support, both bounded above by $h$. Any additional query returns, by subtraction,
$$
 D(p)=p\cdot h-H(p)=\min(p\cdot a,p\cdot b).
$$

After rows $p_1,\dots,p_t$ define
$$
 K_t=\{x\ge0:p_j\cdot x\ge D(p_j),\ 1\le j\le t\}.
$$
Both unknown vectors belong to $K_t$. It has finitely many vertices, which are computable by active equations. For a vector of support $S$ in $K_t$, being a vertex means exactly that its active rows restricted to $S$ have rank $|S|$. All the coordinate constraints off $S$ are already tight.

**Generic query rule.** Use strictly positive integer rows such that at each stage

1. every square minor of the row matrix so far is nonzero,
2. the new row gives pairwise distinct values on the vertices of the previous $K_t$.

The first condition means every square minor of order at most $d$ formed by any equal number of rows and columns. It is preserved by avoiding finitely many proper hyperplanes, since a new minor expands along its new row and the previous minors are nonzero. The second condition also excludes finitely many proper hyperplanes. Hence both conditions can be met inside any prescribed open cone of strictly positive rows by choosing rationally and clearing denominators.

Call a query a match if its returned minimum equals the value on a vertex $v$ of the previous polyhedron. By the second condition at most one vertex matches. At the very next step, use the generic query rule **inside the open cone of rows uniquely minimized at $v$ on the current polyhedron**. The vertex $v$ survived the last answer. This cone is available because $d$ independent tight constraint normals at $v$, all nonnegative, have a full-dimensional open cone of strictly positive combinations. Any such combination forces all these tight equalities at a minimizer.

If this new query returns the value at $v$, then $v$ is one of the two unknown deficits. Stop this phase. Otherwise $v$ was a false candidate, and the same query may match a different vertex, in which case its confirmation takes priority next. With no pending match any generic query is used.

**Accounting.** Call a row a hit for a true deficit when that deficit attains the measured minimum, including ties. After $s$ hits on a vector of support size $s$, it is already a vertex, by the minors condition. Its next hit will therefore be a match, immediately followed by successful confirmation. Any earlier false matches consumed ordinary hits on the true vectors. In particular the phase terminates by query $d+2$ after the axes, since the two support sizes sum to at most $d$.

Suppose the first successful confirmation is at row $j+1$, confirming $a$, of support $S$ and size $s$, matched at row $j$. Among the first $j-1$ rows each profile has at most its support size in hits, since otherwise a true match and successful confirmation would have occurred earlier. Profile $a$ has exactly $s$ hits there, by the vertex criterion. Thus on precisely
$$
 r=j-1-s
$$
of those rows one has $p_l\cdot a>D(p_l)$. These rows are now recognizable and give exact equations for $b$. Their restrictions to $S^c$ are independent by the minor condition, since $r\le|\operatorname{supp}b|\le d-s$. We already know $b_S=0$.

Complete these rows on $S^c$ to a basis with $d-s-r$ coordinate rows. For each desired coordinate $l$, choose $i\in S$ and an integer $M$ with $Ma_i>h_l$. Then
$$
 D(Me_i+e_l)=b_l
$$
because $b_i=0$. This recovers both profiles using
$$
 d+(j+1)+(d-s-r)=2d+2
$$
queries. No prior gap bound or positive lower bound on nonzero deficits was used.

## 2. Lower bound

Call a strict transcript **overloaded** if some true profile wins at least $d+1$ queries, or if it wins $d$ dependent rows. In the prefixes used below the other profile wins either no query or just one pure coordinate query. These prefixes rule out a $2d$-query guarantee.

Fix the actual prefix rows and their numerical responses. Keep the overloaded profile fixed. Vary the other profile within the affine space preserving its assigned answers. If one coordinate was assigned, it strictly beats the fixed profile on the assigned coordinate. Therefore no nonzero integer query is identically tied on this affine space. Avoid the countably many tie hyperplanes in a relatively open neighborhood preserving all strict answers. In the case of zero other rows the pair can likewise be kept incomparable and strictly in the unit box. Now the full adaptive run through at most $2d$ queries has no ties. Some profile lacks $d$ independent winning rows, and a small perpendicular perturbation of just that profile preserves all answers and all strict comparisons. This changes the incomparable pair without changing the adaptive transcript. The same argument applies to an earlier stop.

To force such a prefix, simulate replies $H(p)=p\cdot u$ for a fixed interior vector $u$, for example $(1/2,\dots,1/2)$. Pure queries are positive multiples of coordinate directions. Until every coordinate has been queried purely, the transcript is possible with $A=u$ strictly winning every query. Indeed choose an unqueried coordinate $i$ and make $B$ slightly better there and worse on all the others. Since all observed queries using $i$ also use some other coordinate, a sufficiently small improvement suffices. Thus the algorithm must reach all $d$ pure coordinates by step $d+1$ or incur $d+1$ strict wins for $u$. A duplicate pure query among its first $d+1$ rows also rules out $2d$ total, by repeated rows and a tie-free realization of that prefix.

Consequently consider the pattern of $d$ distinct pure queries and one mixed query $p$ through step $d+1$. If all coordinates are queried by step $d$, the first $d$ are pure and the mixed query is selected after seeing their replies. Otherwise $p$ belongs to the first $d$, and the last pure query has index $i$ absent among those first $d$. The algorithm cannot stop before this pattern is complete, since the corresponding transcripts have multiple incomparable realizations.

If $p$ misses some coordinate $j$, all the simulated replies through step $d+1$ are realizable by taking one profile with small deficit only at $j$ and the other with positive deficits everywhere except $j$, relative to $h=u$. The first profile wins the $d-1$ other axes and $p$, a dependent collection of $d$ rows. This is an overloaded prefix.

Hence $p$ is strictly positive. We arrange that the $d$ pure answers give $h$ and $D(p)=\delta$ for some sufficiently small $\delta>0$. If all pure queries came first, keep $h=u$ and answer the mixed query accordingly. Otherwise set $h=u+(\delta/p_i)e_i$ and change only the last pure answer. Then the earlier mixed reply is exactly $p\cdot u$. Thus the pattern of queries is preserved. For **every** possible index $j$ these same replies are realized by
$$
 a=(\delta/p_j)e_j,\qquad b_l=1/4\ (l\ne j),\qquad b_j=0,
$$
with profiles $h-a,h-b$. Choose $\delta$ so small that all profiles lie strictly in the unit box and $p\cdot b>\delta$ for every $j$. There are still multiple possible pairs, so another query $q$ is necessary.

Choose $j$ minimizing $\lambda=q_j/p_j$. Then $q\cdot a=\lambda\delta$ and $q\cdot b\ge\lambda(p\cdot b)>\lambda\delta$ if $\lambda>0$. If $\lambda=0$ then $q$ has a positive entry elsewhere and the strict inequality again holds. The profile $h-a$ therefore wins $d-1$ axes and both mixed-stage queries $p,q$ strictly, totaling $d+1$. Only the $j$-axis was assigned to the other profile. This is the required overload.

For $d=2$, after the axes each deficit is supported on a different singleton. Query $\delta=D(1,1)>0$ and choose $M\delta>\max h_i$. Then $D(M,1)$ and $D(1,M)$ recover the second and first coordinate deficits respectively, in five total queries. ∎

