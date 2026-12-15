# Where binomial functions first become dependent on a hyperbola

Research derivation with Astra • 14 December 2026

The local conditions of [note 105](105-local-converse.md) have a precise finite-dimensional consequence. On $xy=H$ take the functions
$$
       1,\quad \binom{x}{1},\binom{y}{1},\ldots,
                       \binom{x}{m},\binom{y}{m}.                 \tag{1}
$$
At a prime $p$ test them on all rational pairs with both coordinates integral at $p$. Write $e=\nu_p(H)$, allowing zero. The **first degree $m$ with a dependence modulo $p$** is
$$
  \boxed{\ \tau(p,e)-1,\qquad
  \tau(p,2h+1)=p^{h+1},\qquad
  \tau(p,2h)=(\lfloor p/2\rfloor+1)p^h.\ }                       \tag{2}
$$
The unit part of $H$ has no effect. For $H=N$ the first failure at **any** prime dividing $N$ splits every composite except possibly a prime power, using one gcd. For a larger public $H$ the same evaluation determinants give the exact valuations of the dyadic central binomials. Sections 4–5 give a polynomial-time algorithm even at exponentially large degrees **when the local prime is specified**.

Astra supplied the local determinant minimization and challenged its interpretation as a factoring algorithm. The rank threshold, bit complexity calculation and public determinant construction below develop that starting point. For related background on integer-valued polynomials and orderings see [Amini on tree factorials](https://www.math.ens.psl.eu/~amini/Publications/TreeFactorials.pdf) and [note 104](104-residue-trees.md). We make no priority claim.

## 1. The rank calculation

Put $P=p^h$, $L=pP$, and restrict temporarily to $0\le m<L$. Each binomial is integral locally and its reduction depends only on the argument modulo $L$. For nonnegative integers this follows from
$$
 (1+Z)^x=\prod_j(1+Z^{p^j})^{x_j}\pmod p,
$$
where $x_j$ are the base-$p$ digits. For rational arguments integral at $p$, approximate by integers modulo arbitrarily high powers of $p$. An approximation through $1+\nu_p(m!)$ digits already preserves the values modulo $p$ after clearing factorials. We therefore have the digitwise binomial formula on the full domain. The functions through index $L-1$ form a basis on $0,\ldots,L-1$ by the triangular evaluation matrix with unit diagonal.

**Odd $e=2h+1$.** Exactly one coordinate is zero modulo $L$. Every pair $(r,0),(0,r)$ for $0<r<L$ occurs by taking one coordinate equal to $r$. If $F(x)+G(y)=0$ on these pairs, both functions are separately constant away from zero. A nonconstant such function requires index $L-1$ since
$$
             {\bf1}_{x=0\bmod L}=\sum_{i=0}^{L-1}(-1)^i\binom{x}{i}
                              \pmod p .
$$
At that index the two zero indicators sum to one, giving the unique relation up to scaling. The constant column is counted just once. Thus the nullity is zero through $L-2$ and one at $L-1$.

**Even $e=2h$.** Write $c=H/p^{2h}\bmod p$. Outside the middle stratum the points are $(r,0),(0,r)$ for $P\nmid r$. In the middle they are $(Pu,Pc/u)$ for $u\in\mathbb F_p^\times$, with the last digit taken modulo $p$. Each of these possibilities occurs. Let $\delta(x)$ indicate $P\mid x$ and let $u,v$ denote the digits in position $h$ of $x,y$.

In a relation both one-variable functions are constant outside the multiples of $P$. Hence its column combination has the form
$$
                   C+\delta(x)A(u)+\delta(y)B(v),
                   \qquad A(0)=B(0)=-C .                       \tag{3}
$$
The last equalities enforce the exterior conditions. If $h=0$ there is no exterior. The same representation is obtained by assigning both constant terms to $-C$ where $-C$ is the original combined constant.

A nonzero $\delta(x)A(u)$ of digit degree $r\le p-1$ uses highest index $(r+1)P-1$. Indeed the low-digit indicator uses all indices through $P-1$ with nonzero last coefficient, and the digit polynomial has nonzero top coefficient in the binomial basis. The digit formula multiplies these without cancellation. Thus (3) permits degree through $k=\lfloor(m+1)/P\rfloor-1$. For $k<0$ the supported polynomials vanish and there is no relation.

On the middle stratum only the following equation remains.
$$
                    -C+\sum_{i=1}^k (a_i u^i+b_i(c/u)^i)=0
                          \quad(u\in\mathbb F_p^\times).
$$
The exponents from $-k$ to $k$ yield exactly $\min(2k+1,p-1)$ independent columns. Reduce exponents modulo $p-1$ and use the root bound for degree below $p-1$. The parametrization is injective as a formal column combination, since each supported term is determined separately off the shared constant, with (3) fixing that constant. The nullity is therefore
$$
                  \max(0,2\lfloor(m+1)/P\rfloor-p).
$$
This proves (2), including $p=2$. A relation persists at all larger degrees by zero extension.

## 2. A monotone predicate defined without the factors

For $H=N$ and $0\le m\le N$, take all pairs of integer representatives in $[0,N^{b+2})$ satisfying
$$
                        xy\equiv N\pmod {N^{b+2}} .
$$
Use (1) to define an integer matrix. Ask whether its maximal column minors generate the unit ideal modulo $N$, equivalently whether it has full column rank at every prime dividing $N$. This formulation only uses $N,m$.

At $p^e\parallel N$ each representative pair has valuations summing to $e$. Replacing $y$ by $N/x$ preserves at least $(b+1)e$ digits, enough since $p^{b+1}>m$. Conversely every local rational pair can be reduced modulo $p^{(b+2)e}$ and completed independently at the other primes using $(1,N)$ and Chinese remaindering. Thus the rank calculation applies exactly.

The first negative answer occurs at $m_0=\min_{p\mid N}\tau(p,\nu_p(N))-1$. For every $e\ge1$,
$$
                    p\mid\tau(p,e),\qquad \tau(p,e)\le p^e .
$$
So if $N$ has at least two distinct prime divisors then $1<\gcd(N,m_0+1)<N$. Even ties cause no problem. For example $N=45$ gives $\tau(3,2)=6$ and $\tau(5,1)=5$. The first failure occurs at degree four and reveals 5. For $N=63$ the two values are 6 and 7. The first failure gives $\gcd(63,6)=3$.

Binary search needs $O(b)$ answers. Test primality and perfect powers separately and recurse on proper factors. In the other direction, given the factorization the predicate follows directly from (2). This proves a deterministic polynomial-time Turing equivalence with full integer factorization. The public matrix can have exponentially many columns and far more rows. Its implicit description alone does not evaluate the predicate.

## 3. The exact local index

Let $\Delta_e(m)$ be the least valuation of a square evaluation determinant on $2m+1$ pairs in the **monomial** basis $1,x,y,\ldots,x^m,y^m$. Dependence on $p$ is suppressed. The row span over the local ring $\mathbb Z_{(p)}$ is contained in the free module of rank $2m+1$ and has full rank by the determinant below. It is finitely generated since the local ring is a principal ideal domain. Diagonalizing the inclusion, the sum of the valuations of its diagonal entries is the minimum valuation of a full minor. Indeed every minor is divisible by their product and a generating set realizes the corresponding ideal by multilinearity. The same sum measures the enlargement of the dual lattice from integral coefficients to all locally integer-valued functions in this space.

The change from monomials to (1) is triangular. The least valuation for (1) is exactly
$$
          J_e(m)=\Delta_e(m)-2\sum_{i=1}^m \nu_p(i!)\ge0.          \tag{4}
$$
Consequently (2) is also the first strict inequality in (4).

Set $n=2m+1$, let $n_k$ count the points with $\nu_p(x)=k$, and put $D_j=\sum_{k\ge j}n_k$. Define
$$
 U(n)=\sum_{t=0}^{n-1}\sum_{a\ge0}
                     \left\lfloor t/((p-1)p^a)\right\rfloor .
$$
Then with $\binom z2=z(z-1)/2$ even at negative integers,
$$
 \boxed{\displaystyle
   \Delta_e(m)=
     \min_{n_0+\cdots+n_e=n,\ n_k\ge0}
        \left(\sum_{j=1}^e\binom{D_j-m}{2}
                         +\sum_{k=0}^e U(n_k)\right).}             \tag{5}
$$

Multiply each row by $x_i^m$ and reorder columns. Up to sign the determinant before multiplication equals
$$
       H^{m(m+1)/2}\prod_i x_i^{-m}\prod_{i<j}(x_j-x_i).
$$
Each pair contributes its smaller valuation plus, for equal valuations, the valuation of the difference of the remaining units. Across all pairs the first contribution is $\sum_j\binom{D_j}{2}$. Combining with the powers of $H$ and $x_i$ gives the shifted binomials in (5). Within each stratum the increasing positive units visit every residue class of units evenly at every power of $p$. They minimize the sum of pair valuations simultaneously at all levels, giving $U(n_k)$ as in [note 105](105-local-converse.md). Choices in different strata do not interfere.

## 4. Computing (5) in polynomial time in the bit length of the degree

The obvious count table costs at least $m$ steps. Here is a smaller exact algorithm given $p,e,m$, polynomial in $e,\log p,\log(2+m)$. This is a convex flow scaling argument specialized to (5).

View $D_0=n$ as input at node zero. At node $k$ send $n_k$ units to an exit and the rest $D_{k+1}$ to the next node, with no continuation at $e$. There are $E=2e+1$ edges, counting exits separately. Their costs $U(z)$ and $\binom{z-m}2$ have nondecreasing first differences. At scale $s$, every flow is a nonnegative multiple of $s$ and total input is $s\lfloor n/s\rfloor$. Start at a power of two greater than $n$ with flow zero, then halve $s$ down to one.

**Proximity bound.** Given *any* optimum at scale $2s$, some optimum at scale $s$ differs by at most $(E+1)s$ on each edge. Choose the fine optimum minimizing the sum of absolute flow differences. In units of $s$ the difference is a signed flow. Orient each nonzero difference in the direction of change. By conservation it decomposes into unit paths between exit leaves, with at most one extra unit path starting at the root because the supply changed by zero or one unit. This uses the underlying tree with separate exit leaves.

If a path between leaves uses only differences of magnitude at least two, move the coarse solution two units along that path and the fine solution two units back. Both changes are feasible at their respective scales and preserve the supplies. On each edge the sum of the two costs cannot increase by convexity, including the case of an exact exchange. Both solutions are optimal, so each change preserves its cost. The fine change alone gives an optimum closer to the original coarse solution, a contradiction. Thus every path between leaves consumes at least one edge of difference exactly one. At most $E$ such paths exist, proving the bound.

At each scale keep each continuation flow within that distance of its previous value, clipping to the feasible range. For each allowed incoming amount at node $k$ try every retained outgoing amount no larger than it. Charge the difference to its exit and use the best suffix cost. Work backwards from $k=e$. This uses $O((e+1)^3)$ transitions per scale. The cost $U(z)$ takes $O(1+\log z)$ divisions for positive $z$, using
$$
       \sum_{t<z}\lfloor t/a\rfloor
          =a\binom q2+qr,\qquad z=qa+r,\quad 0\le r<a .
$$
The same identity evaluates the factorial sum in (4). Costs have polynomial bit length. The supplied-prime computation thus skips exponentially many degree states. It does not give the prime to use in that computation.

### Independent short certificates

Only the $e+1$ final counts are needed to certify the minimum. Let $u(t)=U(t+1)-U(t)$ and $d_j=D_j-m$. For every $i$ with $n_i>0$ and every $k\ne i$, the cost change on moving one unit from exit $i$ to exit $k$ is
$$
 u(n_k)-u(n_i-1)+
 \begin{cases}
      \sum_{i<j\le k}d_j& i<k,\\
      \sum_{k<j\le i}(1-d_j)& i>k .
 \end{cases}                                                     \tag{6}
$$
The counts are optimal if and only if all these numbers are nonnegative. Necessity follows by trying the transfers. For sufficiency take the difference from the proposed allocation to any competitor. Decompose it along directed unit paths as in the proximity proof, now with equal supplies. Each path is one of the transfers in (6). There is no cancellation on any edge in this decomposition. By discrete convexity the successive costs of changes on an edge in a fixed direction are nondecreasing. The competitor therefore pays at least the sum of the individual initial changes above the proposed cost. This proves global optimality, even when some changes cost zero.

The list of inequalities can itself be checked by two scans. For increasing $k$ retain the maximum of $u(n_i-1)+\sum_{j=1}^i d_j$ over earlier occupied exits and compare to $u(n_k)+\sum_{j=1}^k d_j$. For decreasing $k$ use the prefix sums of $d_j-1$ instead, with later occupied exits. This takes only $O(e+1)$ marginal evaluations.

## 5. Recovering the original central binomial valuations

Set $A=N^{b+1}$, $H=A^2$ and $0\le m\le 2^b$. On $xy=H$ use the public points
$$
          (A,A),\qquad (t,H/t),(H/t,t)\quad(1\le t\le m).
$$
Let $V_m$ be the absolute rational evaluation determinant in the monomial basis, with $V_0=1$. For each $p\mid N$, all coordinates are locally integral. Both $A$ and $H/t$ have valuation greater than $b$. For any such coordinate $z$ all nonconstant binomials through $m$ vanish modulo $p$ by $\binom zj=(z/j)\binom{z-1}{j-1}$. Subtracting the anchor row in (1) leaves two triangular Pascal blocks with unit diagonal modulo $p$. Thus the public determinant achieves
$$
                  \nu_p(V_m)=2\sum_{t=1}^m\nu_p(t!).
$$
For $m=2^k$ put
$$
                 R_k=\frac{V_m V_{m/2-1}^2}{V_{m-1}V_{m/2}^2}.
$$
Then $\nu_p(R_k)=2\nu_p(C_k)$ simultaneously for every $p\mid N$. In particular
$$
        N\mid C_i C_j\quad\Longleftrightarrow\quad
                N^2\mid\operatorname{num}(R_iR_j)
$$
using the reduced positive numerator. This is exact also at repeated primes. Public coordinates have short descriptions, but forming a determinant at degree $2^b$ or expanding its product of differences still takes exponential work. No polynomial evaluation of this last divisibility test is proved here.

## 6. Checks and limits

* [Direct column reduction](index-ranks.csv) checked the full nullity formulas at 7,708 degrees over 336 prime, exponent and unit choices. A separate calculation checked the index threshold at 662 of these degrees.
* [The public matrix](index-public.csv) was checked separately by enumerating all 3,233,010 congruence solutions for $2\le N\le10$ in total. After local projection and duplicate removal all 63 full-rank decisions agreed with (2). This is a small-input check with exponential enumeration.
* [Scaled flow calculations](index-flow.csv) agreed with all 1,640 full minimizations through degree 40. Five further calculations used $m=2^r-1$ with $128\le r\le1024$. The [24 final counts](index-occupancies.csv) certify all five optima by (6). All 130 directed transfers were checked, with 20 zero-cost ties. At $e=1$ symmetry and convexity also give $\Delta_1(m)=U(m)+U(m+1)$, independently checking the 1,024-bit case.
* [Public determinants](index-carries.csv) at all $2\le N\le63$ gave 4,688 local valuations at positive degrees, 534 dyadic differences and 1,724 ordered decisions. Independent base-$p$ carry counts agreed in every case. The comparisons used small factorizations as a reference.

[Replay details](REPLAY.md) specify the calculations. The separate algorithm in [note 107](107-shifted-squares.md) works directly from $N$ on restricted inputs.
