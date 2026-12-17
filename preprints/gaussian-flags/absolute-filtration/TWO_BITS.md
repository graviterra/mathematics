# Gaussian flags for every partition of two fair bits

**Theorem.** Replace the coordinate universe in [*Shtukas over Spec ℤ*, Definitions 3.2, 4.1 and 5.2](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=8) by two fair bits. Keep every partition, every real jump time, the full permutation group of the four outcomes, and all support, lift and replication tests that fit in these two coordinates. There is an explicit system of filtrations satisfying (O1)–(O7), independence (A2) and density (A3). The same formula works over the rationals and over the algebraic closure of every prime field. The action on the two-dimensional fibres comes from integral matrices of determinant ±1.

The restriction is on the **index universe**. In particular a two-bit path cannot be replicated into two disjoint pairs of bits here. This theorem neither handles the unrestricted index set nor identifies the construction with an unrestricted absolute shtuka. It is a written proof.

## Why three lines

The first bit, second bit and their parity give three balanced partitions. Each pair specifies the full outcome. If one tried to realize these filtrations by adding ordinary scalar random variables on a common probability space, disjoint addition and relabelling would give
$$
  X+Y=X+Z=Y+Z=T.
$$
Then all three variables coincide. The variance of the sum would be four times a bit's variance, while (O2) gives twice that variance. The same issue applies to a shared coordinate basis with normalized counting measure. We allow any **pair** to use its own common basis.

Write $J=\{1,2\}$ and $\Omega=\{0,1\}^J$ with uniform measure. The three balanced partitions are $B_1,B_2,B_3$ in the order above. Take a countable field $K$ and
$$
 V=K^3/K(1,1,1),\qquad L_i=K\bar e_i.
$$
In the first two quotient coordinates these are the spans of $(1,0),(0,1),(1,1)$. Any two are complementary, also in characteristics two and three. Every permutation of $\Omega$ permutes the $B_i$. Use this permutation on the three coordinate classes of $V$. This defines the required group action by the same integral model in all fields.

## All fifteen partitions

Let $h=\log 2$ and $u=H(3/4,1/4)/h$ with natural logarithms. Thus $0<u<1$. On an auxiliary probability space choose independent centred normal variables $C,D,E,R$ with variances
$$
 h/2,\quad h/4,\quad h(u-3u^2/4),\quad h/2
$$
respectively. The last variable enters the flags only through its absolute value. Assign to each partition a scalar $m$, a nonnegative coefficient $s$, and when $s>0$ a distinguished line. The entropy column is in bits.

| Block sizes | Number | Entropy | $m$ | $s$ | Line |
|---|---:|---:|---|---:|---|
| $1+1+1+1$ (discrete, $T$) | 1 | 2 | $2C$ | 0 | — |
| $2+1+1$ ($P$) | 6 | $3/2$ | $3C/2+D$ | $1/2$ | Unique balanced coarsening |
| $2+2$ ($B_i$) | 3 | 1 | $C$ | 1 | $L_i$ |
| $3+1$ ($U$) | 4 | $u$ | $uC+uD+E$ | 0 | — |
| $4$ (trivial) | 1 | 0 | 0 | 0 | — |

Each $P$ has one two-element block. Keeping it and merging its two singletons gives its only balanced coarsening. Thus a chain can use only one distinguished line. The four $U$ partitions have the same image, as permitted by the axioms.

For a chain use the signed scalar scores $m+sR$ with a common sign convention for $R$. Their variances divided by $h$ are exactly the entropy column. The covariance for two comparable partitions, divided by $h$, is the entropy in bits of the coarser one. Indeed $2C$ pairs with every row at that row's entropy. Besides endpoints and equality, the only comparisons are $P$ refining $B_i$ or $U$. For these the two calculations are
$$
 3/4+1/4=1,\qquad 3u/4+u/4=u.
$$
For $U$ itself the squared norm divided by $h$ is $u^2/2+u^2/4+u-3u^2/4=u$.

## From a chain to a filtration

First write the path on the full support. List the successive partitions $P_1=T,P_2,\ldots,P_k$ before the terminal trivial partition, with jump times $t_1<\cdots<t_k$. In particular $P_i$ lasts through $t_i$. Define
$$
 (m_x,s_x)= t_1(m_T,0)+\sum_{i=2}^k(t_i-t_{i-1})(m_{P_i},s_{P_i}).
$$
Only the coefficient of the discrete partition can be negative, so $s_x\ge0$. Put $H_x=m_x+s_x|R|$ and $L_x^{\rm low}=m_x-s_x|R|$. The step at threshold $a$ in each fibre is
$$
 F(x)^a =
 \begin{cases}
 V & a\le L_x^{\rm low},\\
 L_i & L_x^{\rm low}<a\le H_x,\\
 0 & H_x<a .
 \end{cases}
$$
Here $L_i$ is the chain's distinguished line. When there is none the middle case is empty. The thresholds give decreasing, left-continuous flags with both limits and finite second moments. Assign the zero filtration to inadmissible paths if a map on all paths is desired.

Take the base to be the law of $(C,D,E,|R|)$, and $W$ to be the measurable sections of $V$ modulo almost-everywhere equality on that base. A field of subspaces of $V^n$ denotes its full section module in $W^n$. Use half the expected fibre dimension, and use half the expected dimension of $A/(A\cap B)$ for relative dimension. Start with the flags above and zero and close under sums, intersections, matrix images and inverse images. Then take the metric closure in each arity for the expected half-dimension of $(A+B)/(A\cap B)$.

Here are details justifying this choice of ambient space. Over countable $K$ the subspaces in a fixed fibre arity form a countable discrete set. All the operations are measurable and section lifts can be chosen by enumeration. The metric is bounded above and below by positive multiples of the probability of disagreement. Cauchy sequences therefore converge by an almost surely eventually constant subsequence, and all the operations respect convergence since outputs agree wherever all inputs agree. The dimension axioms (D1)–(D4) follow by fibre linear algebra. Monotone sequences stabilize pointwise almost surely, giving (D5) by dominated convergence. Taking the closure gives (A3) by definition and preserves the action.

For a reduction object in (A6) one can instead take **all** measurable fields of subspaces over the residue field or its algebraic closure. This leaves (O1)–(O7) and (A2) intact and accommodates all measurable images of reduction. The density statement (A3) concerns the closure construction.

## Joint laws, relabelling and scaling

In a single fibre the intersection dimension at thresholds $a,b$ is a sum of two joint indicators. If the lines agree, match high to high and low to low. If the lines are distinct, match high to low and low to high, using those two lines as a basis. Scalar flags allow either match. After taking half the expectation this gives the joint upper-tail probability for
$$
 (m_x+s_xR,\ m_y+\epsilon s_yR),
$$
where $\epsilon=1$ in the first case and $-1$ in the second. The independent fair sign of $R$ makes precisely these two matches equiprobable. This proves (O3), including singular Gaussian laws.

For comonotone paths on the full support, both chains fit into one chain, so use $\epsilon=1$. In entropy units with natural logarithms the quantile function is
$$
 x^*(v)=t_1\mathbf 1_{(0,H(T)]}(v)+
 \sum_{i=2}^k(t_i-t_{i-1})\mathbf 1_{(0,H(P_i)]}(v).
$$
The inner product of two such interval indicators is the smaller entropy. The covariance calculation above therefore gives exactly the quantile pairing, including its diagonal, as required by (O2). Smaller supports are checked below. Permuting outcomes transports the unique coarsening line and preserves every coefficient. Scaling all times by a positive number scales both scores. This proves (O1) and (O4).

## Why addition gives the required midpoint

For any two-dimensional fibre write a flag with two jump values as a centre $c$ and a radius $r\ge0$, together with its high line when $r>0$. The weights are $c+r,c-r$. The metric of Definition 2.6 squared, after integrating over the auxiliary space, is the expectation of
$$
 (c-c')^2+
 \begin{cases}
 (r-r')^2 & \text{same line},\\
 (r+r')^2 & \text{different lines}.
 \end{cases}
$$
Indeed the two matches above apply to arbitrary flags. Integration of their positive gaps by the definition of the metric gives the average of the two squared weight differences. For arbitrary test filtrations one obtains fibre representatives by making the countably many rational steps nested off one null set and taking left limits. At each real threshold the result represents the original step by left continuity. The limits at infinity and finite second moments follow from the filtration conditions by monotone convergence and the tail integral formula.

Thus a fibre is a real line for the centre times a collection of half-lines joined at the origin for the radius. The midpoint averages the centres and lies halfway along the unique path between the radii. It satisfies the required squared midpoint inequality against **every** test flag. For points on at most two rays this is the Euclidean identity. When the endpoints use different rays and the test radius $t$ lies on a third ray, the right side minus the left side of that inequality is $2t\min(r,r')\ge0$. Integrate to obtain the midpoint inequality. When the midpoint is represented by one of our filtrations it consequently belongs to the distinguished space. In a basis simultaneously splitting the two flags, twice this midpoint adds corresponding weights. This justifies every use of $\boxplus$ below.

## Singletons and negative jump times

Write $A=C+|R|$ and $B=C-|R|$. The pair $(A,B)$ is the decreasing rearrangement of two independent $N(0,h)$ variables, since $C+R$ and $C-R$ are independent with variance $h$.

A singleton path on bit 1 is determined by its sole jump time $t$. Its extension to both bits has jumps at $0,t$ when $t>0$, with intermediate partition $B_1$. When $t<0$ the jumps occur at $t,0$, and the intermediate partition is $B_2$ because the unused coordinate stays discrete until zero. At $t=0$ it is the zero path. The weights in the fixed basis $(L_1,L_2)$ are therefore **$(tA,tB)$ for every real $t$**. For $t<0$ the high line switches to $L_2$ as it must. Bit 2 gives $(tB,tA)$.

Two singleton paths on the same bit, with times $s,t$, have covariance $sth$, including opposite signs. This proves (O2) on the smaller support, even when their full-support chains are incomparable. The empty support contributes only zero.

For disjoint singleton paths of times $s,t$ on bits 1 and 2, the two-bit product chain releases its first bit of entropy at $\min(s,t)$ and its second at $\max(s,t)$, with the surviving bit determining the high line. The weights are $(sA+tB,sB+tA)$. These are the componentwise sums, giving (O5) by the midpoint formula. Empty supports give the identity. For (O6), translating both jump times or all full-chain times by $b\ge0$ adds the common scalar $2bC$ to both weights on the full support. On a singleton it instead adds $(bA,bB)$ or $(bB,bA)$ in the fixed basis. Each is exactly the scaled full-information flag for its support. Common translation preserves distances in the respective splitting. This also covers the empty support.

## Independence and all replications that fit

A constructible subspace on bit 1 splits in the fixed basis into $S(A)$ and $S(B)$ for the same measurable subspace function $S$. This follows for steps from the singleton formula, and persists under every constructible operation, which acts separately on the two coordinates. On bit 2 write the corresponding pair as $T(B),T(A)$. In each coordinate the space of matrices with columns in one subspace and rows in the other is their ordinary tensor product. Consequently the joint dimension in (A2) is
$$
 \tfrac12\mathbb E[\dim S(A)\dim T(B)+\dim S(B)\dim T(A)]
   =\mathbb E[\dim S(G)]\mathbb E[\dim T(G)]
$$
for $G\sim N(0,h)$. The right side is the product of the normalized dimensions. An empty-support constructible is a constant scalar subspace tensored with $V$, so independence with any other support follows by changing the scalar coordinate basis.

A replication datum preserves each block's cardinality because it transports its coordinate equality relation. Ignoring empty blocks, a two-bit block can occur only once. Its transformation is (O1). With singleton blocks and no duplication, the prescription relabels occupied bit positions, preserving jump times. These cases are again (O1). The only other possibility duplicates one singleton onto both bits. For column $v_i$ with singleton jump $t_i$ and threshold $a_i$, define
$$
 f(z)=\operatorname{rank}_K\{v_i:t_i z\ge a_i\}.
$$
Before doubling, the normalized dimension of the matrix sum in (O7) is $\mathbb E[(f(A)+f(B))/2]$. Afterwards the two times are both $t_i/\sqrt 2$, so the dimension is $\mathbb E f((A+B)/\sqrt 2)$. Both equal $\mathbb E f(G)$. This proves the full matrix statement for every possible replication in the restricted universe, without a simultaneous three-line splitting.

## Why a third bit changes the problem

Write $p$ for any nonzero binary linear form on three bits, $y_p$ for the filtration of its balanced partition with jump at one, and $U_p=y_p^0$. The seven forms are the points of the Fano plane. Its lines are $\{p,q,p+q\}$. Here the plus sign on subscripts is binary addition. All distinct pairs of forms are independent. Every binary basis gives a permutation of the eight outcomes. Thus (O1) and (O5) give the same filtration $y_l$ for the sum of **any** two distinct point filtrations on a line $l$. Also $y_l\boxplus y_p$ is the filtration of the full discrete partition whenever $p$ is outside $l$. This follows by relabelling the disjoint-coordinate identities and uses no associativity assumption on arbitrary midpoints.

### First obstruction, rank two in every characteristic

Suppose we try any model by measurable fields of two-dimensional vector spaces, with half expected fibre dimension and distinguished subspaces closed as in Definition 2.1 with (D5). Every midpoint is the pointwise midpoint described above. To see that the pointwise midpoint belongs to the distinguished space even for a restricted family, its threshold $a$ is
$$
  \bigcap_{n\ge 1}
  \bigvee_{\substack{s,t\in\mathbb Q\\s+t>2a-1/n}}
           (y^s\cap z^t).
$$
Countable joins and meets are represented fibrewise, by taking finite partial sums or intersections and using (D5) and uniqueness of the dimension limit. The formula follows in any common splitting of the two flags. This gives a filtration with finite second moments by the two-weight formula. The midpoint inequality and uniqueness finish the claim. In particular all finitely many identities for the Fano points hold simultaneously off one null set, by comparing rational thresholds.

In a fibre, three flags with the same midpoint for every pair have equal scalar centres. In the tree of radii either all three coincide, or all three lie at the same positive distance from the origin on distinct rays. Indeed their distances to the common midpoint are equal, and in the second case three distinct outgoing directions at that midpoint are necessary. The origin is the only possible branch point.

If the second case occurs on a line $l$, then $y_l$ is scalar in this fibre. Addition of that scalar is injective. The common total therefore makes the four points outside $l$ identical. Any two of those points force the third point on their line to be identical too. Their binary pair sums cover $l$, a contradiction. Hence all seven point flags coincide almost everywhere. Their common pair sum then has variance $4\log 2$, whereas (O2) requires $2\log 2$. This rules out the whole measurable rank-two construction on three bits, even if the two-bit data are changed.

### A quantitative obstruction in arbitrary dimension

The [seven-point argument](GAP.md) gives an independent obstruction for rational arithmetic objects, even if the larger object has no measurable rank-two description.
