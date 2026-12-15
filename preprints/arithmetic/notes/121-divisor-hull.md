# Recovering the largest divisor products from parity and concavity

Research derivation with Astra Ultra • 14 December 2026

The only queried bit $E(n)$ is the parity of representations of odd $n$ as a sum of an even number of consecutive positive integers, as in [note 120](120-consecutive-parity.md). Here are deterministic reductions requiring that bit.

* Every semiprime can be factored, with no ratio condition.
* Let $M$ have $f\ge2$ prime factors counted with multiplicity, all in $[X,(1+1/f)X]$. A proper split can be recovered in deterministic polynomial time with $O(f^3 b)$ measurements, $b=\operatorname{bitlength}(M)$. Remaining factors stay in the corresponding wider relative range as their count drops. The number of distinct divisors may be exponential in $f$.
* For any fixed $f$ and fixed $C$, the method also works with all factors in $[X,CX]$, with constants depending on $C,f$.

The range and number need not be supplied if tried in the searches described below. All results are conditional on a bit evaluator. The data simulations explicitly enumerate divisors to supply the answers.

## 1. Turning two calls into a window

First remove 2 and 3 and handle small factors directly. Write $B=3^r$, $r\ge2$, and take $A$ coprime to $6M$. The cancellation in equation (1) of note 120, with $R=MA$, gives
$$
   E(MAB)\oplus E(MAB/9)\oplus [MA\text{ is a square}]
      =\#\{d\mid MA:y/2<d<y\}\pmod 2,\qquad
                    y=\sqrt{2MA/B}.                               \tag{1}
$$
Indeed the upper extreme contributes the number below $\sqrt{MAB/2}$, whose complementary divisors exceed $y$. The other extreme gives the number below $y/2$. Neither endpoint is integral since the two-adic valuation of $y^2$ is one. The square test removes the parity of the total divisor count. This proof does not assume that $A$ is prime or that its factors are known.

### A movable first interval

Let $p_0\ge128$ be the smallest prime of a composite residual. For any $128\le K\le2p_0$ we can read the parity of proper divisors $1<d\le K$ deterministically. Choose the first $B$ with
$$
                   A_*=\frac{B K^2}{2M}\ge K/8 .
$$
Then $A_*<3K/8$ and $B\ge M/(4K)\ge p_0/8$, so $r\ge2$. Round $A_*$ to the nearest positive integer coprime to 6, making error at most two. Thus $A<p_0$ and
$$
          |y-K|\le K|A-A_*|/A_*\le16,\qquad A<y/2.
$$
A divisor of $A$ alone is below the window. If $c>1$ divides $A$ and $d>1$ divides $M$, then $cd\ge5p_0>y$. The count in (1) therefore measures only divisors of $M$. Use ordinary divisibility tests for the bounded number of integers between the upper integer cutoffs $\lfloor y\rfloor,K$ and between the lower cutoffs $\lfloor y/2\rfloor,\lfloor(K-1)/2\rfloor$. This gives precisely the desired parity since $\lfloor(K-1)/2\rfloor<p_0$.

An earlier version used $\lfloor K/2\rfloor$ as the lower cutoff. The test $M=34453=131\cdot263$, $K=262$ exposed the error. The lower endpoint must retain 131 at equality. Smaller $K$ can be handled by trial division.

### All semiprimes

For $M=pq$, $p<q$, if $q<4p$ then $\lfloor\sqrt M\rfloor$ belongs to $[p,2p)$ and the proper count is odd. If $q>4p$ the first power of two reaching $p$ is below $2p$ and also has odd proper count. The equality case is impossible for odd primes. Try the square root cutoff and all dyadic cutoffs up to it. For each odd answer bisect between 1 and the cutoff, retaining opposite bits. This costs polynomial time. Some trials may leave the guaranteed range, so skip invalid parameters, keep any proper gcd with $A$ and accept only verified factors. At least one entire bisection stays in range. Prime squares are immediate by integer roots.

## 2. Recovering products of several primes

Write the prime factors with repetitions in descending order as $p_1,\ldots,p_f$. A divisor belongs to layer $j$ if its total prime multiplicity is $j$. Copies of a repeated prime are indistinguishable. The greatest divisor in this layer is $p_1\cdots p_j$. Define natural-log coordinates
$$
             z_i=\log(p_i/X),\qquad S_j=\sum_{i=1}^j z_i .
$$
Then $S_0=0$, $S_f=\log(M/X^f)$ are known. The sequence $S$ is concave, since its successive slopes are the sorted $z_i$. A strict gap $z_j>z_{j+1}$ isolates the greatest divisor. Every other divisor in that layer has log at least $z_j-z_{j+1}$ less. Even an extremely long list of lower divisors cannot cancel a measurement taken in this gap.

For the moment suppose $X$ is known, all $0\le z_i\le1/f$, and $X$ is large. The stated interval $[X,(1+1/f)X]$ implies these bounds. For a probe at $0\le t\le j/f$, $1\le j<f$, the ideal upper endpoint of (1) is
$$
 Y=\begin{cases}
       2X^j e^t & 2j\le f,\\
       M/(X^j e^t) & 2j>f .
    \end{cases}                                                   \tag{2}
$$
Let $k=\min(j,f-j)$. The first orientation looks just above the proposed threshold in layer $j$. The second looks just below its complement in layer $f-j$. Reflection $d\mapsto M/d$ makes them equivalent. We claim a deterministic measurement equal to the parity in layer $j$ of the open interval
$$
                    X^j e^{t'}<d<2X^j e^{t'},
           \qquad |t'-t|\le256/X.                               \tag{3}
$$

### Excluding intermediate divisors

The ideal $Y$ lies in $[e^{-1}X^k,2\sqrt e\,X^k]$. Approximate its normalized value $Y/X^k$ within $1/(100X)$ by a rational, giving $\widehat Y$. Choose the first power $B=3^r$ for which
$$
              A_*=B\widehat Y^2/(2M)\ge X/96 .
$$
Since $M\ge X^{2k}$ this gives $B\gg X$, $r\ge2$ for sufficiently large $X$, and $A_*<X/32$. Round to the nearest integer prime to six. Then $A\le X/32+2<X$, so it is coprime to $M$. With $X\ge8192$ we have $|A/A_*-1|\le192/X$, giving $|\log(y/Y)|<256/X$ from the approximation and the square root. In particular
$$
                   0.35X^k<y<3.5X^k .
$$

All divisors of $M$ of layer less than $k$ are at most $e^{(k-1)/f}X^{k-1}\le\sqrt e\,X^{k-1}$. Those of layer greater than $k$ are at least $X^{k+1}$. Thus the unscaled window contains only layer $k$. For every $c>1$ dividing $A$ we have $5\le c\le X/32+2$, hence
$$
             y/c<X^k,\qquad y/(2c)>\sqrt e\,X^{k-1}.
$$
No divisor of $M$ can lie between these two bounds. This eliminates **all** unwanted multipliers of the unknown factorization of $A$. Formula (3) follows by using $t'=t+\log(y/Y)$ in the first case and $t'=t-\log(y/Y)$ in the second.

## 3. Why large gaps suffice to find even the hidden coordinates

Maintain lower bounds $L_j\le S_j\le L_j+W$ with initial $L_j=0,W=1$. Set $\epsilon=W/(4f^2)$. Continue while $\epsilon\ge2048/X$. For every interior $j$ test a grid of step $\epsilon$ from $L_j$ through $\min(j/f,L_j+W)$. The lower bounds will be multiples of the grid step. A positive bit certifies $S_j>t-\epsilon/8$ by (3). Keep the maximum of the old bound and $t-\epsilon$ over all positive answers. Use zero at $j=0$ and a lower approximation within $\epsilon$ at $j=f$.

If $z_j-z_{j+1}\ge3\epsilon$ this new bound is within $3\epsilon$ of $S_j$. This already holds when the old bound was close. Otherwise there is a grid threshold in $[S_j-2\epsilon,S_j-\epsilon]$. The actual threshold is below the largest entry and above every other one. The upper end is high enough because $2\epsilon+\epsilon/8<\log 2$. The answer is one. We do not have to recognize which coordinates have these gaps.

Take the least concave majorant of all the new bounds, then round each ordinate down to a multiple of $\epsilon$. The majorant never exceeds the true concave sequence. It is computed by taking at each index the greatest value interpolated between a pair of bounds spanning that index, also permitting the original value. Between consecutive indices with certified accuracy, including both endpoints, each interior second difference in absolute value is less than $3\epsilon$. The true sequence lies above the chord of its endpoint values by at most
$$
            \tfrac32\epsilon(j-a)(c-j)\le 3\epsilon f^2/8
$$
on $[a,c]$. Subtract the parabola to obtain a convex sequence below its chord. The endpoint losses are at most $3\epsilon$ and rounding costs at most $\epsilon$. Thus every new bound lies within $(4+3f^2/8)\epsilon<W/2$ for $f\ge2$. Halve $W$ and repeat. This interpolation step is why unresolved equalities and small gaps do not accumulate.

At termination $W<8192 f^2/X$, so the interval for $p_1=Xe^{S_1}$ has length $O(f^2)$. Enumerate its integers with outward rounding and test divisibility. There are $O(f^3)$ probes per stage, $O(b)$ stages and polynomial bit lengths. Elementary function approximations require only polynomial bit precision. For example on the bounded argument ranges one may use the exponential series with its geometric tail bound after a constant number of terms and the convergent odd-power series in $(v-1)/(v+1)$ for $\log v$. For a lower log bound use directed rounding within the stated tolerance. If an approximation straddles a grid boundary, one may take a lower bound within $2\epsilon$ at the known endpoint without affecting the chord estimate. If the first stage is already below the stopping limit, trial division through $O(f^2)$ suffices.

### Removing the parameter guesses

Try $2\le f\le b$. In each dyadic size range $[2^s,2^{s+1}]$ try $X$ on a grid of step $2^s/(16f^2)$, including the endpoints. One lies immediately below the least factor. For this choice
$$
          \log(p_1/X)\le\log(1+1/f)+1/(16f^2)<1/f .
$$
The last inequality follows by integrating $t/(1+t)$ from zero to $1/f$. The proof uses only the weaker log bound. Rational $X$ is allowed. Reject guesses inconsistent with the known endpoint, bounds or required unit tests, taking any proper gcd. Cap the search on incorrect branches at the same polynomial limits. A verified split gives smaller residuals still satisfying the relative ratio promise, with their actual multiplicities. Recompute the guesses for each. The quoted probe count in section 3 concerns a correct parameter choice, before this polynomial overhead.

### A fixed wider ratio

For fixed $C,f$ the same proof allows factors in $[X,CX]$. Enlarge $C$ by a constant for parameter guessing. The endpoints in (2) now lie between $c_1X^k$ and $c_2 X^k$ for fixed positive constants. Choose $A_*$ in $[\kappa X,3\kappa X)$ with $\kappa$ so small that $c_1/(16\kappa)>C^f$. Round to an integer congruent to one modulo the product of primes through $\max(6,4c_2)$. The cost in absolute rounding error is constant here. For large $X$, every nontrivial divisor $c$ of $A$ then gives $y/c<X^k$ and $y/(2c)>C^fX^{k-1}$. The error in log threshold is $O_{C,f}(1/X)$. Start with width $W\ge f\log C+1$ and, if needed, use a finer mesh by a fixed factor to keep $3\epsilon<\log 2$. Only a single window around the top is needed, even if the layer spans more than a factor of two. The final search cost has constants depending on $C,f$. This variant does not give a polynomial bound uniform in arbitrary ratios and numbers of primes.

## 4. Checks

[The movable interval checks](consecutive-first.csv) cover 3,242 cutoffs on 14 products. There were 57 changes from the uncorrected answer and no remaining mismatches after adjusting the two endpoints. [The concave reconstruction](divisor-hull.csv) includes 16 examples with two through twelve prime factors, half with repeated primes. All 16 yielded an actual prime at the final search. The tests measured 183,624 windows and checked the complete sequence of true cumulative sums after every refinement. The inputs were deliberately generated in the promised size range. The finite controls use the known prime lists to provide the measurements and to verify the bounds. They do not compute the bit in polynomial time.

The unresolved arithmetic question is how to evaluate $E(n)$ efficiently on the generated inputs. Outside the range conditions one must also handle overlap between different multiplicity layers and divisors of the multiplier. The random reduction in note 120 handles arbitrary input factorizations conditional on the same bit.
