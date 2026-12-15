# A geometric equivalent at one common squared radius

Research derivation • 14 December 2026

Can measurements with a genuinely different mathematical origin yield the rounded moments of [note 86](86-positive-moments.md)? A family of lattice sphere counts does. All measurements use one squared radius and one fixed eight-dimensional building block. Only the number of blocks changes.

## 1. Statement

Let $N\ge 33$ be odd, of binary length $b$. Write $w$ for the largest integer with $(w+1)!\le N$, and put $n=N^{16}$. Let $\Lambda$ be the even unimodular $E_8$ lattice, normalized so its shortest nonzero vectors have squared norm 2. For $a=2,\ldots,4w-1$, define
$$
 R_a(n)=\#\{v\in\Lambda^{\oplus a}:\|v\|^2=2n\},\qquad
 C_k=-2k/B_k\quad (4\mid k),
$$
where $B_k$ is the Bernoulli number. Put $Q=2^{13b+7}$.

**Theorem.** The following approximation task and factoring are equivalent under deterministic polynomial-time reductions. Return one rational multiple of $1/Q$ for each of the $4w-2$ numbers
$$
                \frac{R_a(n)}{C_{4a} n^{4a-1}}                  \tag{1}
$$
within absolute error $1/Q$. Any valid output suffices for recovery. A supplied factorization suffices to produce valid outputs without exact sphere counts.

The input size remains $O(b)$, the squared radius has $O(b)$ bits and the largest dimension is $O(b/\log(b+1))$. The precision required here is exponential in $b$ when expressed as an absolute error. A constant-factor estimate would not give this result. Small even factors and the finite initial range can be handled separately to reduce general factoring to the stated task.

## 2. Explicit bound on the part outside the divisor sum

Use $q=\exp(2\pi i z)$ on the upper half-plane. The theta series of $\Lambda$ is $E_4(z)$, so $R_a(n)=[q^n]E_4(z)^a$. See [Zagier, Elliptic Modular Forms and Their Applications, the lattice example](https://www.mi.uni-koeln.de/NumberTheory/teaching/Seminare/Theta/pages/vortragS07.pdf#page=6). For $k$ divisible by four, the normalized level-one Eisenstein series satisfies
$$
 E_k(z)=1+C_k\sum_{j\ge1}\sigma_{k-1}(j)q^j,\qquad
 C_k=\frac{(2\pi)^k}{(k-1)!\zeta(k)}>0.
$$
See [Voight, Classical modular forms, section 40.2](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_40) and [DLMF 25.6.2](https://dlmf.nist.gov/25.6.E2). Both $E_4^a$ and $E_{4a}$ transform with weight $4a$ under the full modular group.

We need a bound uniform as the dimension grows. Set $F=E_4^a-E_{4a}$. For $y=\operatorname{Im}z\ge1/2$, $\sigma_{k-1}(j)\le2j^{k-1}$ and
$$
 \sum_{j\ge1}j^{k-1}e^{-2\pi j y}
       \le e^{-\pi y}\sum_{j\ge1}j^{k-1}e^{-j}
       \le e^{1-\pi y}(k-1)! .
$$
The last bound follows by integrating $x^{k-1}e^{-x}$ from $j$ to $j+1$ and allowing a factor $e$. Thus $|E_k-1|\le2^{4k}e^{-\pi y}$. Factoring the difference of powers gives $|F|\le2^{19a}e^{-\pi y}$ since $|E_4|\le 1+2^{16}$. On this region
$$
                  y^{2a}|F(z)|\le 2^{19a} a^{2a}
$$
by maximizing $y^{2a}e^{-\pi y}$. This expression on the left is invariant under the modular group. Every orbit reaches the region. Indeed maximize the imaginary part by minimizing $|cz+d|$ over coprime integers $c,d$, then translate the real part into $[-1/2,1/2]$. Inversion cannot further increase the height, so the resulting modulus is at least one and the height at least $\sqrt3/2$.

Integrate the Fourier coefficient on the horizontal line $y=1/n$. This gives
$$
          |[q^n]F|\le e^{2\pi}2^{19a}a^{2a}n^{2a}.
$$
Using $C_{4a}^{-1}\le2(4a)^{4a}$ yields the normalized error
$$
 \left|\frac{R_a(n)}{C_{4a} n^{4a-1}}
                 -\frac{\sigma_{4a-1}(n)}{n^{4a-1}}\right|
          \le 2^{11+27a}a^{6a}n^{1-2a}
          \le N^{16-19a}\le N^{-22}\le 1/(4Q).                 \tag{2}
$$
Here $a\le4b\le N$ for $N\ge33$, and $2^{11+27a}\le N^{7a}$ for $a\ge2$. The last inequality uses $b\ge6$. The power 16 in the choice of the shell is a sufficient bound. No optimality is claimed.

With the factors of $N$, compute the divisor sums in (2) by their Euler products and round to the nearest multiple of $1/Q$. This gives error at most $3/(4Q)$ in (1). The coefficients $C_{4a}$ defining the normalization are rational and can also be computed in polynomial time by the Bernoulli recurrence. For example, the common denominator bound $(k+1)!$ for $B_k$ follows from that recurrence, and the displayed formula for $C_k$ bounds the numerator size.

## 3. Recovering the factors

After removing any already known full prime powers let $M$ be the odd residual and divide each supplied observation by the exact known factor $\sigma_{4a-1}((N/M)^{16})/(N/M)^{16(4a-1)}\ge1$. Subtract one. With $j=a-2$ and $0\le j\le4w-3$, the result is within $2/Q$ of
$$
                   s_j=\sum_{t\mid M^{16},\ t>1} t^{-7}(t^{-4})^j.
$$
Use the error from (1) and (2) and allow one additional nearest rounding. Recompute from the original observations after each removal.

As in note 86 take $m=2w-1$ and use the matrix of $s_{1+i+j}-z_hs_{i+j}$ with $0\le i,j<m$. Here $z_h=(h^{-4}+(h+1)^{-4})/2$. If the least prime $D$ of $M$ exceeds $h$, the true matrix is negative semidefinite. Otherwise use the coefficient vector of
$$
                P(X)=\prod_{\substack{r\mid M,\ r>D\\r\ \mathrm{prime}}}
                                          X(X-r^{-4}).
$$
The degree is at most $m-1$. For $t\ge D^2$ the absolute value of each factor at $t^{-4}$ is at most its absolute value at $D^{-4}$. To see this, their ratio is
$$
                  (D/t)^4\frac{|(r/t)^4-1|}{(r/D)^4-1}.
$$
When $r>t$ the fraction is at most one. When $r\le t$ its numerator is at most one and the denominator at least $1/D$, while $(D/t)^4\le D^{-4}$. The ratio of the sum of absolute coefficients of a factor to its value at $D^{-4}$ is
$$
                  D^4\frac{r^4+1}{r^4-D^4}
                  \le D^4\frac{r+1}{r-D}\le D^5 .
$$
The first inequality follows by using $r^4-D^4\ge r^3(r-D)$ and the second by the odd-integer gap.

Normalize the quadratic form by $P(D^{-4})^2$. The leading term is at least $D^{-7}(D^{-4}-(D+1)^{-4})/2\ge3D^{-12}/8$. The negative tail has magnitude at most $D^{-4}\sum_{t\ge D^2}t^{-7}<D^{-16}/3$. With $k$ other primes, the margin per squared Euclidean coefficient norm therefore exceeds $1/(6D^{10k+12})\ge1/(6N^{12})$. The same penalty $6m/Q$ and positive-definiteness comparison as in note 86 work since $10m/Q<1/(6N^{12})$. Bisection locates $D$. Remove all copies and repeat.

## 4. Numerical controls

The [sphere table](sphere-moments.csv) separates eight direct small-shell tests from eleven tests of the reduction with $n=N^{16}$. For the direct tests the shell exponent was deliberately reduced to 3 or 4. We computed exact coefficients of powers of $E_4$ by truncated integer convolution. All eight lists decoded correctly. The observed normalized difference from the divisor term was at most $1/Q$ throughout six of the eight lists, sufficient with the two nearest roundings. At $N=9$ and $21$ with exponent 3, the measured accuracy was below that sufficient threshold. The successes on those two inputs are outside that guarantee. Neither is a test of the universal choice of exponent 16.

At exponent 16 the generator used known factors to form the normalized divisor sums, then rounded them. Equation (2) certifies the validity of those responses to the geometric problem. All eleven lists were decoded, including an input with nine distinct primes. No direct enumeration at the large radius was attempted. The missing operation is a computation of the normalized lattice counts to the prescribed precision from the compact description alone.
