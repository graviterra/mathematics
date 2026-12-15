# Four sums on a row of shifts, with an exact first failure

Research derivation • 14 December 2026

For each $N\ge2$ let $s$ be its least prime factor. The new object here is an average over the **upper** argument of the binomial coefficient. It is different from the original product of two specified central entries. [Note 85](85-window-zeros.md) gives a reduction from factoring and hence from the original problem to zero tests on this average at short widths. Computing the average efficiently is open.

Use $g(x)=\gcd(N,x)$, including $g(0)=N$, and integers $k\ge1$. Write
$$
\begin{aligned}
 G_N(k)&=\sum_{x=0}^{N-1}\gcd\left(N,\binom{x}{k}\right),\\
 L_N(k)&=\sum_{x=0}^{N-1}\operatorname{lcm}_{0\le j<k}g(x-j),\\
 B_N(Z)&=\prod_{p^e\parallel N}p^{e-1}\big(p+e(p-1)Z\big),\\
 H_N(k)&=\sum_{x=0}^{N-1}\prod_{0\le j<k}g(x-j).
\end{aligned}
$$
Take $\binom{x}{k}=0$ for $x<k$. Although $B_N$ was written using prime factors, the three sums have definitions from $N,k$ alone.

**Theorem.** For all $k\ge1$,
$$
               G_N(k)\le L_N(k)\le B_N(k)\le H_N(k).              \tag{1}
$$
The first inequality is strict exactly for $s\le k<N$. Both later inequalities are strict exactly for $k>s$. Thus on every composite input the first width where the binomial sum differs from the polynomial is **exactly the least prime**. Width $s$ has an isolated behavior on composites, with $G<L=B=H$. On a prime input all four agree through $k=N$.

## 1. Part of the information survives taking a single maximum

At every $x$ the gcd in $G_N$ divides the lcm in $L_N$. For $x<k$ the window contains zero and both equal $N$. For $x\ge k$ the valuation at $p$ of the binomial is the sum over $h\ge1$ of
$$
        \#\{0\le j<k:p^h\mid x-j\}-\lfloor k/p^h\rfloor .
$$
Each summand is zero or one. It can be one only at a level at or below the largest valuation of a window entry. Capping at $e$ proves divisibility. For $k<s$ the denominator $k!$ is a unit at all relevant primes and at most one entry per prime can contribute, so there is equality. At $s\le k<N$ take $x=k$. The binomial equals one and the window contains $s$. At $k\ge N$ every window in the sum contains zero.

In particular, the original single entry with upper argument $2^i$ has gcd dividing the corresponding lcm of the gcds of the integers from $2^{i-1}+1$ through $2^i$. The pointwise relation holds for arbitrary nonnegative upper arguments, even outside the interval summed here. Testing that lcm quickly would be a different algorithmic problem.

## 2. The exact lcm sum and its breakpoints

The Chinese remainder theorem makes reduction of a uniform $x$ to each prime power independent. For the lcm, the local factor reaches $p^h$ exactly when the window contains a multiple of $p^h$. This has probability $\min(k,p^h)/p^h$. Expanding $p^v=1+\sum_{h=1}^v(p^h-p^{h-1})$ yields
$$
 L_N(k)=N\prod_{p^e\parallel N}
      \left(1+(1-1/p)\sum_{h=1}^e\min(k,p^h)\right).             \tag{2}
$$
Replacing the minima by $k$ gives $B_N(k)$. This is exact until $k>s$ and strictly increases the expression thereafter. The extension of (2) to real positive $k$ has a downward jump in its derivative at every prime power dividing $N$ and nowhere else. Only one factor changes slope at such a point and all factors are positive.

## 3. Arbitrary shift sets and a sharp inequality for the product

Use any list $a_1,\ldots,a_k$ of integer shifts, repetitions allowed. For one prime power put $u_j=\gcd(p^e,x-a_j)$. Then
$$
          \prod_{j=1}^k u_j\ \ge\ 1+\sum_{j=1}^k(u_j-1)
$$
by expanding the product in the nonnegative $u_j-1$. Strictness occurs exactly when two or more $u_j$ exceed one. The mean of $u_j-1$ on the local ring is $e(1-1/p)$ by the level calculation above. The product of the local means of the left side, times $N$, is the sum of the window products over the global ring. It is therefore at least $B_N(k)$, with equality precisely when
$$
                 \gcd(N,a_j-a_i)=1\quad\text{for all }i<j.
$$
A collision modulo any prime occurs on a positive fraction of inputs. For consecutive shifts the first such collision is at $k=s+1$. This finishes the proof of (1). In particular every admissible arrangement of a given size supplies the very same scalar. Taking more arrangements at that size cannot provide independent measurements of the factors.

## 4. A connection to a classical sum

Let $P(n)=\sum_{x=0}^{n-1}\gcd(n,x)$, Pillai's gcd-sum function. The grouping $P(n)=\sum_{d\mid n}d\,\varphi(n/d)$ and the usual multiplicative viewpoint are reviewed by [László Tóth, A Survey of Gcd-Sum Functions, equations (1)–(3)](https://cs.uwaterloo.ca/journals/JIS/VOL13/Toth/toth10.pdf#page=1). From the same local mean at exponent $ke$ we obtain, for every positive $k$,
$$
                  P(N^k)=N^{k-1} B_N(k).                       \tag{3}
$$
It is the **normalized** value that is polynomial in $k$. The mean can also be written
$$
             B_N(k)/N=\sum_{d\mid N}\frac{\varphi(d)}{d}
                                          k^{\omega(d)} ,
$$
where $\omega(d)$ counts distinct prime divisors. This follows by choosing for each prime either zero or a positive exponent through $e$. Every positive choice contributes the same factor $k(1-1/p)$.

The identity relates an average of a short binomial column on $N$ to a gcd sum on a power of $N$. Computing either sum term by term is expensive. The local formulas use the missing factorization. The use of consecutive powers in [Shunia's deterministic reduction from abundance](https://arxiv.org/abs/2611.34242) concerns the ordinary divisor sum $\sigma(N^j)$. Here the function is $P$ and the short-width expression uses the original modulus.

## 5. Example and checks

For $N=15$, $B_N(k)=(3+2k)(5+4k)$. At $k=3$ it gives 153. The lcm and product sums equal 153. At $x=3$ the gcd of the binomial is one, while the lcm is three.

The [window table](window-envelope.csv) covers $N=2,\ldots,1023$ and 42,363 pairs of modulus and width. It checks 11,518,589 individual divisibilities, with 3,743,191 strict inequalities. All four quantities were strictly ordered in 31,264 rows. There were also 9,198 shift lists tested, including 2,144 attaining equality, and 1,301 directly enumerated gcd sums on powers for (3). The full width scan through $N+2$ was restricted to $N\le255$.
