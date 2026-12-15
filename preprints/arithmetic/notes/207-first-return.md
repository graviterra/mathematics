# The first occupied interval determines every later coefficient test

Research derivation • 15 December 2026

The [reader of note 206](206-gaussian-digits.md) can ask for a coefficient of a polynomial of length nearly the square of the shortest odd period. It suffices to search for the first returns up to twice that period. All subsequent support questions reduce to integer divisions. The search works in the original residue ring, including at prime powers. [Note 208](208-regularized-cycles.md) goes further and recovers the coefficient values as well.

## 1. The search and its cost

Take the odd input $N$ with at least two distinct prime factors, its bit length $b$, a unit $a$, and $x=a^{2^b}\bmod N$. Write $d_p$ for the order of $x\bmod p$ and $d=\min_{p\mid N}d_p$ for analysis. Define $S(t)=\gcd(N,t^b)$. It includes each maximal prime power of $N$ entirely or not at all. The preliminary answer $S(x-1)>1$ ends the search as before. Otherwise all $d_p$ are odd and at least three.

For $i=2,3,\ldots$ set $m=2^{i-1}$. Test the odd indices
$$
                    j=m+1,m+3,\ldots,2m-1
$$
in contiguous blocks, by taking $S$ of the product of $1-x^j$ in each block. Stop on the first interval with a nontrivial result. Keep all the occupied blocks in that interval.

**Uniqueness.** On entry to any interval, $d_p>m$ at every prime. This holds initially. If $d_p\le 2m$, it is one of the odd indices and the next positive multiple exceeds $2m$. If $d_p>2m$, no hit occurs. This also proves the assertion at the next interval when the current one is empty. Consequently different occupied blocks have coprime supports. Within only those blocks compute $S(1-x^j)$ individually, using the block support as modulus if desired. The nontrivial values are exactly
$$
                   G_j=\prod_{p^e\parallel N,\ d_p=j}p^e
                   \qquad(m<j<2m).
$$
Several primes may share a return and several different returns may occupy one block. Neither case needs a factorization.

All preceding coefficient tests in note 206 have support one. At the first hit the support is $D=\prod_j G_j$ by (1) there. If $D<N$ the transcript ends with that split. If $D=N$ we now have the entire local order partition. At any later length $L$ requested by the reader, the support is
$$
                    \prod_{\lfloor L/j\rfloor\ {\rm odd}}G_j .
$$
Use the same stop on a split or unique odd denominator. The strict bound proved in note 206 applies to every query. When two distinct orders occur at the first hit, the search already exposes a proper divisor even if the digit stream would require many more steps.

## 2. Computing blocks without expanding the interval

Set $B=2^{\lfloor(i-2)/2\rfloor}$, $H=m/(2B)$, $u=x^{m+1}$, $z=x^2$ and
$$
          P(T)=\prod_{0\le j<B}(1-u z^jT),\qquad w=z^B.
$$
Build the polynomial by doubling, multiplying the current length-$s$ polynomial by itself at $z^s T$. The block values are $P(w^h)$ for $0\le h<H$. Put $c_j=w^{\binom j2}$. Then
$$
             P(w^h)=c_h^{-1}\sum_{j=0}^{B} P_j c_j^{-1} c_{j+h}.
$$
One convolution with the first list reversed evaluates all the blocks. All $c_j$ are units even when two evaluation points coincide at some primes. This is the standard fast geometric progression method. See [Bostan and Yurkevich on fast q-factorials](https://arxiv.org/abs/2012.08656). The first-return restriction explains why localizing only the occupied blocks is sufficient here.

Since $H=B$ or $2B$, doubling and convolution cost $\widetilde O(\sqrt m)\operatorname{poly}(b)$ bit operations by integer packing with enough bits per slot. At most $b$ blocks are occupied at the first hit. Scanning them individually, summing over the geometrically increasing interval lengths, and computing the remaining transcript cost in total
$$
                      \widetilde O(\sqrt d)\operatorname{poly}(b).
$$
The cases $d=1$ require only the preliminary test. The estimate is input sensitive. We have $d\le(\sqrt N-1)/2$, so the worst bound here has a fourth root of $N$. For the directional averages the [older fifth-root calculation](203-aligned-masses.md) has a better worst bound. This procedure answers a different, base-dependent question whose answer may give a split.

## 3. Checks

The [original census replay](first-return.csv) agreed at all 10,491 support positions, including the stopping decisions. Among 9,368 input and base pairs there were 5,885 initial identity hits, 3,161 first intervals with partial support and 322 with full support. Of those 322, the original reader later split 212 and returned a common odd order in 110. In 45 cases a block contained multiple distinct orders.

The [larger controls](first-return-large.csv) include 24 inputs used for the averages and six designed to make the order comparison late. For the last one,
$$
\begin{aligned}
 N&=4722366829903009106117,\\
 d_1&=34359739629,\qquad d_2=34359739631 .
\end{aligned}
$$
At base two both first returns are in a single block at index 36. The largest block polynomial has degree 131,072. The reader's first differing digit occurs at index 69, corresponding to a product with $590295810358705651712$ linear factors. We verified its entire **support sequence** against orders computed using the known generating primes. No such polynomial was expanded. The constructed primes differ by four and are easy to recover by difference of squares. The length here measures the depth of that particular coefficient test, with no inference about general factoring difficulty.
