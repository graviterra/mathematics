# What can a whole collection of square-root readings predict?

Research derivation • 14 December 2026

The [single-measurement bound](167-shifted-measurements.md) left open the use of many measurements together. Here we study two ways to combine them. First allow arbitrary joint processing to construct a list of residue predictions. Next let each small prime use its own reading of the full input as well. In both models we count how often the sufficient lattice score can be reached. The estimates are uniform over the processing rules.

Throughout, $X\le P,Q<2X$ are integers, $N=PQ$, and $b$ is the bit length of $N$. Logs in this note are natural. The initial observations are any of the values
$$
                      M_d=\lfloor 2\sqrt{N/d}\rfloor,\qquad d\ge1.
$$
Use a fixed polynomial-size menu of integer indices for the box, even if the actual queries are adaptive. In particular the entire range $d\le b^C$ can be used. A list of shifts, gcds between observations or an arbitrary function of the resulting vector adds nothing to the number of possible vectors.

## 1. Cells and a list bound

Give the procedure $J=\lfloor N/X\rfloor$ also. Partition $[X^2,4X^2)$ into intervals of constant $J$ and constant readings. There are $O(X\,\mathrm{poly}(\log X))$ intervals. Each observation is monotone with at most $4X+1$ values, so count the union of change points. Each interval lies inside a strip of width $X$ in the product. For fixed $P$ the strip contains at most one integral $Q$ since consecutive products differ by $P\ge X$.

Here is a useful score bound in one interval. Allow arbitrary nonnegative real weights $w_{\ell,j,u}$ on residue classes $u\bmod\ell^j$ for any finite collection of prime powers. When counting a power $\ell^j$ require all smaller positive powers of that prime to be in the collection too. Use
$$
  S_w(P)=\sum_{\ell,j}\log\ell\,\left(2w_{\ell,j,[P]_{\ell^j}}-
                                      \sum_u w_{\ell,j,u}^2\right),\qquad
  D=\sum_{\ell,j}\log\ell.
$$
This includes weighted gcd measurements for pairwise coprime auxiliary moduli. To score $\gcd(M,P-a)$ give the same weight $t$ to the reduction of $a$ at each primary level of $M$ and zero to other entries. This yields $2t\log\gcd(M,P-a)-t^2\log M$. The squarefree case includes the multiple candidate weights of [note 101](101-weighted-prefix.md). No implementation of arbitrary real weights is needed for these upper bounds.

For every $P$ let $v_P$ have one entry $\sqrt{\log\ell}$ in each block, at its true residue. Scale the weight vector by the same factors and call it $W$. Then
$$
     S_w(P)=2\langle W,v_P\rangle-\|W\|^2,\qquad
     \langle v_P,v_{P'}\rangle\le\log |P-P'|\quad(P\ne P').
$$
Indeed equality of residues through a prime power implies that power divides the difference. Different levels of the same prime are paid for by the corresponding valuation.

If $m$ distinct integers in an interval of diameter at most $e^{T-1}$ have score at least $T>1$, their mean vector $\bar v$ satisfies
$$
    T\le 2\langle W,\bar v\rangle-\|W\|^2
       \le\|\bar v\|^2\le D/m+(1-1/m)(T-1).
$$
In particular $m\le D+1$. Subdivide the whole range of $P$ into intervals of this size. For $D$ polynomial in $b$, the number of possible $P$ at score $T$ is at most
$$
                    O((D+1)(1+X e^{-T})).
$$
The same bound is valid for $2P$ in place of $P$ at constant-factor cost. A bounded number of special affine tests with their own slopes can also be handled when coefficients are units at the corresponding moduli, since one may convert the target into a residue of $P$.

The input modulus itself is used separately as in [note 30](30-mixed-residues.md). For a balanced divisor its optimal contribution is $(\log P)^2/\log N=\tfrac12\log X+O(1)$. Thus a sufficient total score up to the usual polynomial slack still requires an auxiliary score $T=\tfrac12\log X-O(\log\log X)$. Allow polynomially many profiles in each cell, even choosing the best one with hindsight. Summing the bound over the cells gives
$$
         \boxed{\#\text{ qualifying ordered pairs}\ \le X^{3/2+o(1)}.}  \tag{1}
$$
If an arbitrary additional message selects one of $L$ lists per cell, multiply the bound by $L$. For example $L=X^{1/2-\epsilon}$ still leaves a power saving. The exponent $3/2$ in this argument has a simple origin. It costs roughly half the logarithm of the divisor to complete the score, and a cell still allows roughly $X$ possible divisors.

## 2. Local access to more bits of the input

Now a profile may give each prime $\ell\le (\log X)^A$, $A\ge1$ fixed, its own function of $N\bmod\ell$ in addition to the shared cell. At this prime let the credit for a proposed residue $u$ be any nonnegative number $a_{\ell,n}(u)$ satisfying
$$
           \sum_{u\bmod\ell} a_{\ell,n}(u)\le1
                      \quad\text{for every } n\bmod\ell .         \tag{2}
$$
These functions can differ between cells. This permits the positive part of every squarefree score block above, including the option to skip a block after seeing its score. In fact if $s$ entries have $2w_u-\|w\|^2>0$, the sum of the positive parts is at most $2\sqrt{s}\|w\|-s\|w\|^2\le1$.

**Local bound.** Given any fixed $\kappa>0$, at most
$$
            X^{2-\min(1/4,\kappa)/A+o(1)}
$$
ordered prime pairs satisfy
$$
          \sum_\ell (\log\ell) a_{\ell,[N]_\ell}([P]_\ell)
                      \ge\kappa\log X                              \tag{3}
$$
for at least one of polynomially many profiles per cell. The functions may use different product residues at all the primes. This extends the kind of local-information question in [note 102](102-local-information.md) to an input-dependent strip. The proof needs no distribution assertion for primes in a thin strip.

### Counting residue pairs in one strip

For $X^2\le U<4X^2$, $1\le R\le X^{1/4}$ and any residues $a,c\bmod R$, the number of integer pairs in the box with
$$
                U\le PQ<U+X,\qquad P=a,\quad Q=c\bmod R
$$
is $O(X/R^2)$, uniformly. Both residue conditions are modulo $R$.

Here are details of an elementary exponential-sum proof. For $P=a+Rk$ write $F(k)=U/(R(a+Rk))-c/R$. A qualifying $Q$ forces the distance of $F(k)$ to the nearest integer to be at most $1/R$. Each $k$ gives at most one $Q$. Bounded $R$ are immediate, so take $R\ge8$. On the relevant real interval of length $O(X/R)$,
$$
                     F''(k)=2UR/(a+Rk)^3\asymp R/X .
$$
For each $1\le j\le R$ we have
$$
    \left|\sum_k e^{2\pi i j F(k)}\right|
               \ll \sqrt{jX/R}.
$$
Indeed the consecutive differences of $jF$ increase, their range has length $O(j)$ and successive spacings are comparable to $\lambda=jR/X$. Remove the differences within $\sqrt\lambda$ of an integer. There are $O(j/\sqrt\lambda)$ such indices. On each of $O(j)$ remaining intervals the differences lie between two consecutive integers and stay at least $\sqrt\lambda$ from both ends. The sum on such an interval is $O(1/\sqrt\lambda)$ by telescoping. Explicitly write each term as the difference of two consecutive terms divided by $1-\exp(2\pi i\Delta)$, where $\Delta$ is that phase difference in cycles. The reciprocal has bounded endpoint values and total variation $O(1/\sqrt\lambda)$ along the interval by its cotangent expression. This proves the displayed estimate, with an endpoint term absorbed.

Put $L=\lfloor R/4\rfloor$. The nonnegative function
$$
         L^{-2}\left|\sum_{j=0}^{L-1}e^{2\pi i jx}\right|^2
$$
is at least $4/\pi^2$ for distance at most $1/R$ from an integer, by the sine formula. Its constant coefficient is $1/L$ and the sum of all Fourier coefficients is one. Summing over $k$ gives $O(X/R^2+\sqrt X)=O(X/R^2)$ as claimed.

### Counting simultaneous credits

Set $Z=(\log X)^A$ and take
$$
       t=\left\lfloor(\min(1/4,\kappa)-1/\log\log X)
                      \,\log X/\log Z\right\rfloor .
$$
For an ordered tuple of $t$ different primes let $R$ be their product. Then $R\le X^{1/4}$. On nonzero residues at a prime, summing $a_{\ell,uv}(u)$ over pairs $u,v$ costs at most $\ell$ by (2), since $v\mapsto uv$ is a bijection for each fixed nonzero $u$. Set the pair contribution to zero at nonunits. The Chinese remainder theorem and the strip estimate bound the sum of the product of the credits over pairs in one cell by $O(X/R)$. The constant is independent of $t$.

At a prime pair meeting (3), the sum over ordered distinct tuples of products of the **log-weighted** credits is at least $(\log X/\log\log X)^t$. Each earlier choice removes at most $\log Z$ of the sum. In the opposite direction the total in one cell is at most
$$
                 O(X)\left(\sum_{\ell\le Z}\frac{\log\ell}{\ell}\right)^t
                     \le O(X)(O(\log^2 Z))^t .
$$
Divide by the lower bound and sum over cells and profiles. The resulting saving in powers of $X$ is $\min(1/4,\kappa)/A-o(1)$, proving the local bound. For the balanced lattice condition even $\kappa=1/3$ suffices for large $X$.

## 3. Finite optimum and scope

The [49 counts](joint-cells.csv) use all ordered integers in dyadic boxes, with no primality restriction. Take only the strip $J=\lfloor PQ/X\rfloor$ as common reading. For units at a modulus $R$, compute the best possible number of correct predictions of $P\bmod R$ from the strip, the local product residue alone, and the two jointly. These optima allow an arbitrary table learned from the entire census. For $X=4096$ and $R=7$, among 12,327,121 unit pairs the three optima are 2,168,781, 2,057,446 and 2,456,217. Even the best joint table succeeds on just under 20 percent in this example. Two enumerations of the strips agreed on every count. The [replay guide](REPLAY.md) includes cases beyond the proven strip range as controls.

The restriction here is on how the auxiliary scores are generated. Additional global computations using the fine bits of $N$ can lie outside both models. The proof does not bound the performance of arbitrary lattice algorithms, including exact roots appearing below a sufficient score, and makes no complexity lower bound for factoring. [Note 169](169-order-decoding.md) uses global modular powers to obtain scores with a different source of information.
