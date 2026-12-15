# Recovering a period from a single bit of a digit count

This reduction forces a statistical difference of constant size. It uses a random quadratic Boolean function of **one digit at a time**. The observation is one specified bit of the number of digits passing the test. No digit at a particular hidden position is requested.

The unproved step is rapid evaluation of this count bit. A single digit is cheap to compute. There can be exponentially many digits in one count.

## 1. The precise oracle

Let $N>1$, $b=\operatorname{bitlength}(N)$, $1\le a<N$ a unit, $A=N+a$, and $1\le c<N$ a unit. Write $c/N$ in base $A$ by ordinary division. Digits are numbered from zero after the radix point. For a nonnegative integer $k$ put
$$
                     L=4^k,\qquad W=2^{k+1}=2\sqrt L .
$$
Take $0\le s<2W$. Use an arbitrary Boolean polynomial $f$ of degree at most two on the bits of a digit, with leading zeros to width $\operatorname{bitlength}(A)$. Let
$$
    K(c,f,m)=\sum_{i=0}^{m-1} f(d_i(c)),\qquad
    \mathcal B(c,f,k,s)=
       \left\lfloor \frac{K(c,f,L+2s)}{W}\right\rfloor\bmod2 .    \tag{1}
$$
The bits of $f$ are computed in $\mathbb F_2$ and summed as integers. The queried bit index is always $k+1$ starting with index zero. Equivalently the word whose digits are examined is $\lfloor c A^{L+2s}/N\rfloor$ padded on the left to $L+2s$ digits. There is no need to form this integer for the reduction.

**Theorem.** A uniform classical algorithm for (1) polynomial in $b$ when $4^k\le N$ gives a classical verified expected-polynomial-time factoring algorithm for all $N$, hence a solver for all the requested divisibility questions. The algorithm can also tolerate a bounded error in the oracle if fresh independent repetition makes each bit reliable to the required precision. The reduction itself uses randomness.

To see why digits can carry a period, let $y_i=c a^i\bmod N$, using least nonnegative representatives. Then
$$
                 A y_i=N d_i+y_{i+1},\qquad
                 d_i=y_i+\lfloor a y_i/N\rfloor .
$$
The digit map is strictly increasing in $y_i$ and the remainder step is multiplication by $a$. With $r=\operatorname{ord}_N(a)$ there are $r$ distinct digits followed by exact repetition. Starting at any integer offset $t$ is implemented with $c=a^t\bmod N$. No knowledge of $r$ is required.

## 2. Short descriptions of four-wise independent signs

Choose the constant, all linear terms and all squarefree quadratic coefficients of $f$ independently and uniformly. The values on any four or fewer **distinct** digits are independent unbiased bits. Here is a direct proof.

The evaluation vectors of the monomials would be dependent only if some nonempty subset summed to zero over $\mathbb F_2$. The constant term excludes odd subset sizes. The linear terms exclude two distinct inputs. Four inputs with zero linear sum have the form $v,v+u,v+w,v+u+w$ for independent $u,w$. Choose linear forms $\alpha,\beta$ taking values $(1,0)$ and $(0,1)$ respectively on $(u,w)$. The product of the affine forms $\alpha(x-v),\beta(x-v)$ is 1 at exactly one of the four points. Reducing squares to linear terms gives an allowed polynomial, contradicting dependence. This proves full row rank and hence uniform values.

A linear hash alone need not have this property. The product term resolves a four-point cancellation.

## 3. How to read overlap with a middle bit

Consider two length-$L$ stretches starting at offsets 0 and $t$. Suppose $r\ge 2L$ and $4W\le L$. Let $m$ be the number of digits in the first set absent in the second. Each stretch has no repetitions and each has $m$ unique positions after canceling common digits. Define $D$ to be the first count minus the second count, before lengthening. By four-wise independence,
$$
           \mathbb E D^2=m/2,\qquad
           \mathbb E D^4\le3(m/2)^2 .
$$
Indeed $D$ is half a signed sum of $2m$ unbiased signs. In the fourth moment only pairs and fourth powers survive. For $m>0$, Hölder's inequality implies
$$
        \mathbb E|D|\ge
             \frac{(\mathbb E D^2)^{3/2}}{(\mathbb E D^4)^{1/2}}
             \ge\sqrt{m/6}.
$$

First imagine adding the same random integer $s$, uniform in $[0,2W)$, directly to both counts. Compare the bit in (1). For fixed counts the probability of disagreement equals the distance from $D/W$ to the nearest even integer. This follows by counting shifts of a half interval in a cycle of length $2W$. For $y=|D|/W$ the distance is at most $y$ and at least $y-y^2/2$. The latter follows on $[0,1]$ from equality to $y$, on $[1,2]$ from $(y-2)^2\ge0$, and beyond 2 from nonpositivity of the bound. Consequently the ideal disagreement rates obey
$$
 \begin{array}{lll}
  m\le L/128 &\Longrightarrow& \Pr[\mathrm{different}]\le1/32,\\
  m=L &\Longrightarrow& \Pr[\mathrm{different}]
          \ge1/(2\sqrt6)-1/16>0.141 .
 \end{array}                                                     \tag{2}
$$
Only the second and fourth moments have been used.

The oracle cannot add $s$ to a count. Instead ask for **$2s$ additional digits**. Their count has mean $s$ and variance $s/2\le W$ for fixed $s$, since the longer stretch has distinct digits. Take $v=W^{2/3}$. The probability that the additional count differs from $s$ by more than $v$ is at most $W/v^2$. The probability the ideal shifted count lies within $v$ of a boundary of the bit is at most $(2v+2)/W$ by uniformity of $s$ conditional on the original count. These bounds need no independence between the original count and the added count. By a union bound over the two stretches the actual disagreement probability differs from the ideal by at most
$$
                           6W^{-1/3}+4/W .                      \tag{3}
$$
For $W\ge 2^{24}$ this is less than $0.024$. Thus the actual rate is below $0.056$ for near matches and above $0.117$ for disjoint stretches. The constants here are conservative.

Estimate the probability by comparing two calls using the same fresh $f,s$ in each trial. Declare a match below $0.085$. Accuracy $0.02$ suffices for both promises. The variance bound and a union bound give polynomial sample size even for an adaptive polynomial list of comparisons, using fresh randomness at each comparison. For example if the total possible number of comparisons is $J$, take $10^4 J$ trials per comparison to make the probability of any such estimate failing at most $1/16$. This follows from variance at most $1/4$ per trial. The answer between the two promised regimes may be either value.

## 4. Recovery without a supplied scale

For $r\ge2L$, the quantity $m$ is $\min(L,\operatorname{dist}(t,r\mathbb Z))$ by the overlap of two cyclic intervals. Hence the test accepts if $t$ is within $L/128$ of some multiple, and every accepted $t$ is within strictly less than $L$ of a multiple, on correctly estimated comparisons.

Try all scales $L=4^k$ with $2L\le N$ above the threshold of section 3. On the desired branch $L$ is the largest power of four with $2L\le r$, so $2L\le r<8L$. No branch needs to know it has that property.

1. On $[2L,8L]$ try points in increasing order of mesh $L/128$. Keep the first accepted point $x$. A point within $L/128$ of $r$ exists. Thus $x\le r+L/128$. Since $x\ge2L$ and $2r-x\ge r-L/128>L$, necessarily $|x-r|<L$.
2. Set the new scale to $L'=L/4$. On $[x-L,x+L]$ use mesh $L'/128$, keeping an accepted point. If this is the first refinement, every point is at least $L$ from zero and at least $r-L-L/128$ from $2r$. Both exceed $L'$. At later steps the search range lies within twice the previous scale of $r$, already at most half the original scale. Thus an accepted point has distance less than $L'$ to $r$ itself. Replace $x,L$ by this point and the new scale and repeat while the threshold is met.
3. When the next scale is below threshold, try the remaining integer candidates directly by modular powering. Also try all small orders up to twice the first allowed scale to cover the cases where no good scale exists. These are absolute constants for the theorem, although unreasonably large for a direct implementation. At every stage drop a branch that finds no candidate, verify $a^t=1\bmod N$ on any proposed positive order, and take the smallest verified candidate across branches. A verified candidate is always a multiple of $r$. On a correct execution the desired branch returns $r$ itself.

There are $O(b)$ scales, $O(b)$ refinements per scale and a constant number of grid points per refinement. Trial offsets on incorrect branches can be restricted to polynomial bit length. Using a random unit $a$ and the gcd argument in [note 42](42-ordinary-periods.md) gives a proper factor with constant probability for an odd input with at least two distinct prime factors. Repeating and checking gives the theorem. Small inputs can equivalently be handled by direct trial division. No use is made of the factorization of an order.

## 5. Finite checks and the unresolved cost

[The overlap experiments](digit-orbits.csv) used seven moduli, including prime powers, a nonsquarefree product, an even input and the all-negative example 976724869 of [note 07](07-counterexamples.md). We chose lengths 1,024, 4,096 and 16,384. For 128 reproducible masks per row we used **every** allowed value of $s$ at four offsets. The 802,816 mask and offset-parameter combinations gave the following totals. The repeated values of $s$ for a fixed mask are not independent trials.

| Distance between starts | Disagreements | Range of per-row rates |
|---|---:|---:|
| $L/128$ | 19,584 | 2.16%–2.73% |
| $L/2$ | 159,926 | 17.81%–22.97% |
| $L$ | 226,962 | 25.36%–31.77% |

All lengths are **below** the conservative threshold of the proof. The seven orders were used to verify distinctness in the experiment. No hidden order was passed to an implementation of the large-scale search, and no large-scale search is claimed. The finite computations explicitly traversed the digit stretches. The [replay guide](REPLAY.md) gives the exact convention for the masks and comparisons.

The remaining question is the cost of (1). Each requested digit can be reached by a modular power and a division in polynomial time. Reading them all still takes $\Theta(L)$ digit visits. There is a simple way to see why keeping just the low bit of the count and taking the requested bit are different operations. In $\mathbb F_2[Z]$ the requested bit is
$$
            [Z^W]\prod_{i=0}^{L+2s-1}(1+f(d_i)Z).
$$
Indeed the product is $(1+Z)^K$, and binary expansion of $K$ gives one factor $1+Z^{2^j}$ per occupied bit. The needed coefficient index $W=2^{k+1}$ can itself be exponential in the input length. The formula alone does not provide a short evaluation.
