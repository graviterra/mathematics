# A sharp obstruction from four rational supports at a time

Take any candidate construction that assigns a reading to a tuple of subspaces of fixed dimensions, in a way that respects all changes of coordinates. Give it as many dimensions and score levels as desired. Even if the scores are nonlinear and the assignment is discontinuous, **four comparisons already force a mean squared error of at least 1/2** under the hypotheses below. There is an example attaining the bound.

The argument needs only the cost of comparing two sums with one reading in common. It applies to a larger class than [exterior counts](EXCHANGE.md). A coordinate change need not act by a prescribed representation on the output. The idea is to build auxiliary points four at a time and apply the flag midpoint inequality. This gives a quantitative test even when coordinate invariance fails.

## Hypotheses

In each of finitely many slots $j$, choose a rational vector space $V_j$ with seven $m_j$-dimensional subspaces $A_{p,j}$ indexed by nonzero binary three-vectors, with $m_j>0$. A binary line consists of $p,q,p+q$. Assume each outside subspace meets the span of an entire line trivially. Every binary basis thus gives a direct sum of three point spaces. Write $m=(m_j)_j$.

A rule assigns a finite real-scored flag $F(P)$ on a common rational space to each tuple $P$ of subspaces of dimensions $m$. The seven original readings are $F(A_p)$. They satisfy the product frame laws, with mean zero and variance one. Write $\boxplus$ for addition in a common splitting of two flags and $d^2$ for the mean squared difference in a common splitting. Use the cost

$$
B(Q,P,R)=d^2(F(Q)\boxplus F(P), F(Q)\boxplus F(R)).
$$

Assume exact plane–spectator independence, or directly the four bounds on line costs used below. For a binary line $q,p,r$ this cost is at most the maximum frame defect $D$. This follows from [exact independence of the plane and spectator](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/nested-geometry/CRITERION.md) by adding the same independent outside reading to both sums. Only four such cancellations are needed. For an independent triple the cost is 2 by cancellation in its joint splitting. These statements concern only the seven original readings.

For triples whose members are pairwise disjoint in every slot, assume the cost is unchanged by applying the **same** element of $\prod_j\mathrm{GL}(V_j)$ to all three entries. For example, this holds whenever changing basis on the inputs transports all flags by one invertible map on the output. No equivariance between different choices of bases on the three entries is assumed. Invariance of the individual sum distributions would be insufficient. We need their comparison.

## The orbit of a triple

For one slot suppress $j$ and define the excess $e=\dim(Q+P+R)-2m$. It lies between zero and $m$. It classifies ordered pairwise-disjoint triples up to invertible linear changes of coordinates. Indeed the space of relations in the external direct sum has dimension $m-e$, and projects injectively to each summand by pairwise disjointness. Choose a basis of relations and extend its three projected bases in their respective summands. Matching the resulting bases for two triples matches the relation kernels. The induced isomorphism on the spans extends to the ambient space.

For tuples we can therefore write $c(e)=B(Q,P,R)$ using the vector of excesses. In particular $c(m)=2$. The next construction realizes every excess in the allowed box.

## A square adds excesses, with clipping

Take two vectors $0\le e,f\le m$ and put $g_j=\min(m_j,e_j+f_j)$. In each slot choose $3m$ independent vectors $q_i,u_i,v_i$ in three groups indexed by $1\le i\le m$. Let $Q$ be spanned by the $q_i$. Choose two subsets $E,F$ of sizes $e,f$ with union of size $g$, using the first $e$ and last $f$ positions. For $a,b\in\{0,1\}$ take $P_{ab}$ spanned by the vectors

$$
u_i+(a+2b)q_i+
  \big(a\,\mathbf 1_{i\in E}+2b\,\mathbf 1_{i\in F}\big)v_i .
$$

All these supports miss $Q$. For two different corners equality of vectors first matches the $u_i$ coefficients. The distinct $q_i$ slopes then force them all to be zero. Modulo $Q$, the number of different $v_i$ slopes gives the excess. The first pair of opposite edges has excess $e$, the other pair has excess $f$, and **both diagonals** have excess $g$. In particular the coefficients 1 and 2 cannot cancel when the two changes go in opposite directions.

At each corner take the flag $F(Q)\boxplus F(P_{ab})$. The sum of the two squared diagonals is at most the sum of the four squared sides. To see this, take the midpoint of one diagonal and apply the [midpoint inequality](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/REDUCTION.md) at the two remaining vertices. Then bound the other squared diagonal by twice the sum of their squared distances to that midpoint. It follows that

$$
c(\min(m,e+f))\le c(e)+c(f).
$$

We used no common splitting of the four flags, no monotonicity of $c$, and no independence on any artificial point.

## The four-line bound

Choose an ordered binary basis $x,y,z$, write $d=x+y$, $e=x+z$, $f=y+z$, $g=x+y+z$, and take the four lines $gdz,gey,gfx,dxy$. Denote their excess vectors by $a,b,c',u$. The [four-loss inequality](EXCHANGE.md#1-four-lines-cover-a-points-dimension) gives $a+b+c'+u\ge m$ coordinatewise. For a direct derivation see [the rational subspace proof](lean/TetraStereo/Combinatorics/FourCuts.lean). Two applications of the square bound to pairs and one to the results give

$$
2=c(m)\le c(a)+c(b)+c(c')+c(u)\le 4D.
$$

The [four-direction example](../four-directions/FOUR.md) attains $D=1/2$. Its positive rule is defined at every four-dimensional support by exterior inclusion count, and the exterior action transports that rule under all coordinate changes. Negative flags only enter the example and the full independence requirement.

## A quantitative way to leave this class

Suppose the cost can vary by at most $\delta$ between any two triples with the same excesses. Define $c$ to be the supremum within each class. It is enough to have finite oscillation on the four line profiles, the two intermediate profiles and $m$. Each square diagonal now has cost at least $c(\min(m,e+f))-\delta$. Its sides are bounded above by the two suprema. Each original line profile has supremum at most $D+\delta$, and $c(m)\ge 2$. The three square applications give

$$
\boxed{2\le 4D+7\delta}.
$$

## The full cube improves seven to five

Only the four line profiles and the full profile need an oscillation bound. For each slot separately choose four subsets $E_k$ of the $m$ positions with sizes equal to the four corresponding excesses. They can cover every position by the four-loss inequality. For example, read successive segments of those lengths from a cyclic list of the positions. At vertex $a\in\{0,1\}^4$ let $P_a$ be spanned in each slot by

$$
u_i + \left(\sum_{k=0}^3 2^k a_k\right) q_i
+ \left(\sum_{k:i\in E_k}2^k a_k\right) v_i.
$$

Again the $q_i$ slopes distinguish vertices. An edge in direction $k$ has the corresponding line excess. At antipodal vertices the last slopes differ in every row, since every position is covered and the largest changed power of two exceeds the sum of all smaller ones. Thus antipodes have the full profile. Each edge has squared cost at most $D+\delta$, and each antipodal pair has squared cost at least $2-\delta$.

Group the bits into two pairs, in cyclic order 00, 01, 11, 10 within each pair. This gives a four-by-four grid. Each choice of a pair of opposite rows and a pair of opposite columns gives a quadrilateral whose diagonals are cube antipodes. Sum its inequality over the four choices. The eight antipodal costs are bounded by the sum of all row and column diagonal costs. Each of the eight rows and columns is itself a square, with diagonal sum at most $4(D+\delta)$. Hence

$$
8(2-\delta)\le 32(D+\delta)
\quad\Longrightarrow\quad
\boxed{2\le 4D+5\delta}.
$$

Any such extension of a sequence with $D\to0$ must therefore have within-class variation with lower limit at least **2/5**. If all independent ambient triples have cost 2, the same argument gives a lower limit of **1/2**. Binary relabelling alone never required invariance under all rational changes of support coordinates.

[Lean proof](lean/TetraStereo/Combinatorics/OrbitCost.lean) checks the square row-slope table, derives the quadrilateral inequality from the midpoint hypothesis, and proves the exact and robust inequalities given the indicated square or grid costs. The orbit classification, construction of the supports, spectator cancellation and flag interpretation are written arguments. The abstract problem requires neither a support model nor extensions to all subspaces.
