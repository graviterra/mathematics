# One parity of coprime odd integers recovers both primes

Research derivation • 14 December 2026

Let $N=pq$ with distinct odd primes, $b=\operatorname{bitlength}(N)$. Given odd $A$ and $s$ a power of two, ask for one bit

$$
 \mathcal H(N,A,s)=
 \sum_{\substack{0<x<AN/2\\x\ \mathrm{odd}\\\gcd(x,N)=1}}
        \left\lfloor\frac{s x}{AN}\right\rfloor\pmod2.
 \tag{1}
$$

The interval length can be exponential. The coprimality test uses the **original** $N$, even when $A$ shares a prime with $N$.

**Theorem.** At most $4(b-3)$ adaptive queries with $1\le A<s\le 2^b$ and deterministic polynomial extra bit work recover the factors. When $(2/N)=-1$, $A=1$ suffices throughout and only $b-3$ distinct queries are needed. Conversely the factors give (1) in polynomial time. Hence on these semiprimes the parity, the two-coefficient query and factoring are equivalent under deterministic polynomial-time oracle reductions, using [notes 01](01-signatures.md) and [02](02-linear-reduction.md).

This theorem constructs the multiplier that separates competing bit choices. **Computing (1) efficiently from the unfactored modulus is still open here.** The interval restrictions are simple. The difficult operation is summing with the gcd filter in place.

## 1. The unfiltered function

For positive odd $m$ put

$$
 h_s(m)=\sum_{\substack{0<x<m/2\\x\ \mathrm{odd}}}
                  \left\lfloor\frac{s x}{m}\right\rfloor\bmod2,\qquad
 \epsilon(m)=\begin{cases}0&m\equiv\pm1\bmod8,\\1&m\equiv\pm3\bmod8.\end{cases}
$$

Here $(-1)^{\epsilon(m)}=(2/m)$ by the [supplementary law for Jacobi symbols](https://dlmf.nist.gov/27.9). The bit $\epsilon$ is additive on products modulo two. We use addition of bits in $\mathbb F_2$.

For $s=2^k$ with $k\ge3$ the function $h_s$ is even and periodic modulo $2s$, with

$$
                  h_s(m+s)+h_s(m)=\epsilon(m). \tag{2}
$$

To prove this, let $V(t)=\lfloor(t+1)/2\rfloor$ be the number of positive odd integers below a positive nonintegral $t$. Count each integer threshold in the floor in the opposite order.

$$
 h_s(m)=(s/2-1)V(m/2)+\sum_{j=1}^{s/2-1}V(jm/s)\pmod2.
$$

All arguments are nonintegral. This formula extends to negative $m$ with $V(-t)=-V(t)$. In shifting $m$ by $s$ the first term changes by a multiple of $s/4$, even. Each summand changes by $\lfloor j/2\rfloor$ plus, for odd $j$, the indicator that $\lfloor jm/s\rfloor$ is even. The sum of $\lfloor j/2\rfloor$ here is $(s/4)(s/4-1)$ and the number of odd $j$ is $s/4$, both even. The resulting difference is

$$
                       \sum_{j<s/2,\ j\ \mathrm{odd},\ j>0}
                                \lfloor jm/s\rfloor\bmod2.
$$

Swap thresholds again. There are $s/4$ positive odd $j<s/2$, so the last sum is congruent to

$$
 \sum_{u=1}^{(m-1)/2} V(su/m)
 =\sum_{u=1}^{(m-1)/2}
       \left(\lfloor su/m\rfloor-\lfloor su/(2m)\rfloor\right).
$$

For any positive integer $v$ coprime to $m$, the parity of $\sum_{u\le(m-1)/2}\lfloor 2vu/m\rfloor$ is the Jacobi sign bit of $v$ by the generalized Gauss lemma proved in [note 60](60-primitive-rank.md). Taking $v=s/2,s/4$ leaves the sign bit of 2. This proves (2), and applying it twice gives periodicity. The convention at $m=1$ is the empty sum.

Each $h_s(m)$ is cheap. Write $x=2j+1$ and sum $\lfloor(2sj+s)/m\rfloor$ for $0\le j<\lfloor(m+1)/4\rfloor$. For a general floor sum $\sum_{0\le j<n}\lfloor(aj+c)/m\rfloor$ remove the integer parts of $a/m,c/m$ with contributions $\lfloor a/m\rfloor n(n-1)/2$ and $\lfloor c/m\rfloor n$. After reduction write $an+c=mn'+c'$ with $0\le c'<m$. If $n'=0$ stop. Otherwise transposing the summation gives the same sum with $(n,m,a,c)$ replaced by $(n',a,m,c')$. Indeed the number of $j$ at threshold $l$ is $\lfloor(an+c-ml)/a\rfloor$ for $1\le l\le n'$. Denominators follow the Euclidean algorithm. All integers used have polynomial bit length.

## 2. What the oracle supplies

Inclusion-exclusion and substitution $x=dy$ for odd $d\mid N$ give the exact observation

$$
 Y(A,s)=\mathcal H(N,A,s)+h_s(AN)+h_s(A)
                    =h_s(Ap)+h_s(Aq). \tag{3}
$$

The endpoints $h_s(AN),h_s(A)$ are public, and no modulus change is needed. Only the symmetry of an unordered pair remains.

## 3. Lifting low bits

Start one trial for each $x=1,3,5,7$ modulo eight. At step $k=3,\ldots,b-1$ let $H=2^k$ and $0<x<H$ be the current odd representative. The two choices for the next representative are $x,x+H$. The partner modulo any power of two is $N/x$, with division by the modular inverse. For a proposed choice $z$, predict

$$
                   h_s(Az)+h_s(A(N/z\bmod 2s)). \tag{4}
$$

**Different characters.** If $\epsilon(N)=1$, use $s=H,A=1$. Modulo $2H$ the partner changes by $H$ too. By (2) the sum changes by $\epsilon(N)=1$. Exactly one choice matches (3). The trial starting at $p\bmod8$ keeps the true low bits. All trials can reuse the same queries.

**Equal characters.** Suppose $\epsilon(N)=0$. For this part track the unordered pair modulo $H$ up to simultaneous negation. Use $s=2H$ and define

$$
 D(z)=h_s(z+H)+h_s(z).
$$

This bit is periodic modulo $s$, since (2) applies to both terms with the same $\epsilon$. Also $D(z+H)+D(z)=\epsilon(z)$. Let $y=N/x\bmod 2s$. Choose $\eta\in\{1,-1\}$ with $t=\eta y\equiv x\bmod8$. Such a choice exists by equality of the characters.

The prediction for either lift is independent of the unknown bit above the one being tested. Indeed changing $x$ by $s$ changes the partner by $s$ modulo $2s$. The resulting change is $\epsilon(Ax)+\epsilon(Ay)=0$. Swapping the two components or negating them both preserves the prediction by evenness. For the change by $H$ itself,

$$
 \frac{\eta N}{x+H}\equiv t-Ht/x\equiv t-H\bmod 4H.
$$

Here $H^2$ is a multiple of $4H$ and $t/x\equiv1\bmod4$. Choose $A\equiv1\bmod4$. Evenness allows the partner to be replaced by $t$, so the change in (4) equals

$$
                   D(Ax)+D(A(t-H))=D(Ax)+D(Axc),
 \qquad c=(t-H)/x\bmod 2H. \tag{5}
$$

If $c=1$ then $t\equiv x+H\bmod 2H$. The two choices simply exchange the components if $\eta=1$ or exchange and negate both if $\eta=-1$. Keep $x$ without asking anything.

## 4. Constructing a separating multiplier

Otherwise $c\equiv1\bmod8$ and $c\ne1\bmod 2H$. Successive squaring reaches $1+H\bmod 2H$. At each squaring the valuation of the difference from one increases by exactly one until that stage, because the factor $c+1$ contains exactly one power of two. Find $r$ with $c^{2^r}=1+H\bmod 2H$.

Start $A_0=1$ if $\epsilon(x)=1$ and $A_0=5$ otherwise. Consider the bits

$$
                   D(A_0 x c^j),\qquad 0\le j\le 2^r.
$$

The two endpoints differ by $\epsilon(A_0x)=1$. Bisection needs just $r$ midpoint evaluations to find adjacent unequal values, always keeping a half whose endpoints differ. No monotonicity is assumed. All powers are computed modulo $2H$. With $j$ the left index, take $A=A_0 c^j\bmod 2H$, an odd integer congruent to one modulo four. Equation (5) now equals one. One answer to (1) selects the correct equivalence class at the next level.

This is the useful distinction between being able to choose the next experiment and being able to evaluate it. Bisection evaluates **unfiltered** sums only. It never needs $p$ or $q$.

## 5. Finish and the role of signs

In a trial with a correct starting class, the true lifts remain in the chosen class by induction. Both true factors are less than $2^b$. For every candidate $x$ at the end test $\gcd(N,x)$ and $\gcd(N,2^b-x)$ and accept only a proper factor. Testing $\gcd(N,-x)$ in the second position would repeat the first test. The distinction mattered at $N=319$ in a precursor implementation.

Each trial uses at most $b-3$ oracle bits. The modular powers, floors and bisections all take polynomial time. With factors, (3) evaluates the oracle directly. For unrestricted $N$ the inclusion-exclusion sum has more terms, and the same two-candidate argument need not apply. [Note 60](60-primitive-rank.md) gives the exact amount of cancellation for arbitrary odd $N$, and [note 61](61-parity-tests.md) records the tests.
