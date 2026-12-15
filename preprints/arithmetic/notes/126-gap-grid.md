# An exact description of the cubic failures

Research derivation • 14 December 2026

Do the missed numbers share a structure? For the bounded cubic in [note 122](122-paired-cubic.md) there is an exact answer. The distance of the **half-gap between the primes** from one particular grid accounts for nearly all the failures in the data. A second product constraint accounts for the rest. Even the successes that use a fractional quotient have a precise explanation.

This describes failure to recover a factor. Under the decision theorem's promise, a failure to split still gives a correct negative decision. The criterion below uses the factors to characterize the behavior of a search that itself receives only the product.

## 1. The grid

Retain $M=pq$, $p<q$ distinct odd primes, $P=2^a$, $U=2^t\le P$, bounds (1) of note 122 and the tightened search of its section 3. Define
$$
 B=(q-p)/2,\qquad X=(p+q)/2-P,\qquad
 S_0=\lfloor(|M-P^2|+H^2)/P\rfloor,\qquad
 R=S_0+\lfloor H^2/(P-H)\rfloor,\qquad m_0=\lfloor(H+R)/U\rfloor .
$$
Let $G=\gcd(P/U,U)$ and
$$
        d=U/G,\qquad g=2^{\lfloor(\log_2 d)/2\rfloor},\qquad
        J=U/\gcd(g,q-p),\qquad T_0=\lfloor\sqrt{R^2+X^2}\rfloor .
$$
Then the bounded search splits $M$ **if and only if** some nonnegative multiple $n$ of $J$ satisfies
$$
                 |B-n|\le T_0,\qquad |n(B-n)|\le U m_0 R.         \tag{1}
$$
This statement about its output does not require the complexity bounds (2) in note 122. Without them the number of lifts tried may be large.

### Proof, including fractional quotients

Let $S=2X$. The search enumerates $W,T$ satisfying $|W|\le R^2$, $|T|\le2m_0R$ and the two congruences of note 122. For a successful trial, the tested sum must be the sum of the actual primes, by uniqueness of the proper factor pair. Set
$$
       Z=P^2+PS+UT+W-M=B^2-X^2+UT+W .
$$
Then $UG\mid Z$. Multiplying the cubic equation by the appropriate scale yields
$$
           Z(S^2-4W)=U^2 T^2,\qquad
                    4 B^2 Z=(2Z-UT)^2 .
$$
The second identity follows by eliminating $W$. Since $B>0$, $Z$ is the square of a rational number and an integer. Put $n=(2Z-UT)/(2B)$, which must be an integer. Hence
$$
           Z=n^2,\qquad UT=2n(n-B),\qquad W=X^2-(B-n)^2.          \tag{2}
$$
The condition $UG\mid n^2$ is equivalent to $U/g\mid n$ because all moduli are powers of two. Under this condition $U\mid 2n(n-B)$ is equivalent to $U\mid 2Bn$. Together these are exactly $J\mid n$. The two absolute bounds now give (1), using $|X|\le S_0/2\le R$. If $n<0$, zero satisfies both bounds whenever $n$ does.

Conversely, take any indicated $n$. Equations (2) give integers $W,T$ meeting the two bounds. Since $UG\mid n^2$ and $UG\mid P$, (2) also forces $W\equiv M\bmod U$ and $T\equiv(M-W)/U\bmod G$. The cubic holds and $|S|\le S_0$. Thus the correct sum is tested. This proves necessity and sufficiency, including $n=0$.

The quotient $n/U$ need not be integral. At $U\le\sqrt P$ the grid spacing is exactly $U$. At larger $U$ shared low bits of the two primes can make the effective grid finer. In the original sample 1,980 splits required this extra effect.

### Consequences

For a labeled factor pair the check needs only a constant number of candidate multiples. Intersect $[B-T_0,B+T_0]$ with the nonnegative grid. Below $B$, $n(B-n)$ is concave, so its minimum occurs at the first or last available grid point. Above $B$, $n(n-B)$ increases. Thus it suffices to check the first available point and the two neighbors of $B$, discarding points outside the interval.

For fixed $P,H,M$ the split sets are **nested**. Indeed
$$
 \log_2 J=\max\big(\min(t,\lceil a/2\rceil),\ t-\nu_2(q-p)\big)
$$
is nondecreasing with $t$. The coarser grid is a subset of the finer one. Also $U\lfloor(H+R)/U\rfloor$ never increases when $U$ doubles. Both tests in (1) survive a move to a finer grid. One search at the smallest permitted $U$ therefore covers every coarser search with these same bounds. This is a dependence between the tests, even when the binary digits being queried differ.

One may remove the second source of misses at constant cost under the original complexity bounds. Replace $2m_0R$ by $\lceil 2(H+2R)2R/U\rceil$ in the bound on $|T|$. Every $n$ satisfying the first bound has $|B-n|\le2R$ and $n\le H+2R$, so the second bound is automatic. The enlarged lift count stays bounded since $R\le4H^2/P\le H$ and $H^3\le PUG$. A further refinement $U\mapsto U/2^j$ costs at most order $2^{3j}$ trials starting from the bounds of note 122, since the first list grows by at most order $2^j$ and the second by at most order $2^{2j}$. This remains polynomial when $j=O(\log b)$. Arbitrarily fine refinement is expensive.

## 2. Two independent tests of the classification

| Sample | Too far from grid | Only second test fails | Integer quotient suffices | Requires fractional quotient |
|---|---:|---:|---:|---:|
| [Original 27,291 cases](gap-grid.csv) | 21,483 | 104 | 3,724 | 1,980 |
| [Fresh 5,280 cases](gap-grid-holdout.csv) | 4,837 | 2 | 379 | 62 |

On both samples the criterion predicted every outcome of the direct cubic search. In the fresh sample at the smallest scale satisfying note 122 there were 441 successful splits. One and two further halvings, keeping $H$ fixed and running the actual cubics, gave 783 and 1,417. All coarser scales were checked by the labeled grid rule. The sample generator deliberately selects factors near a power of two. These counts are not population probabilities.

For example $p=1044833$, $q=1052329$, $P=2^{20}$, $H=4096$ give $M=1099508066057$, $X=5$, $B=3748$, $R=T_0=35$. At $U=256$ the nearest point is 3840, at distance 92. At 128 it is 3712, at distance 36, missing by one. At 64 the point 3776 is 28 away and passes both tests. This is the difference between looking again at a coarser resolution and obtaining a genuinely different view.

## 3. The shape of the proved parameter ranges

Set $u=\log_P U$ and $h=\log_P H$. The two complexity inequalities in note 122 form a polygon in these coordinates. Up to the fixed small-size conditions its upper boundary is
$$
 h_{\rm cubic}=\min\left\{\frac{2+u}{4},
                    \frac{1+u+\min(u,1-u)}3\right\}.
$$
The change of active constraint is at $u=2/5$. The horizontal part starts at $u=2/3$. For $u\ge1/2$ the [weighted lattice](123-carry-curve.md) raises the boundary to
$$
                    h_{\rm curve}=\min\{(1+3u)/4,\ 2/3\}.
$$
The plateau begins at $u=5/9$. The exponent $2/3$ in $P$ corresponds to $1/3$ in the product scale. The plateau is where the number of lifts of the **combined** carry becomes the active restriction. These are sufficient bounds for particular algorithms. A proof giving a larger domain could change the shape. The grid intervals are exact for the specified search and are a different kind of boundary.
