# Counting modular square roots with one binary prefix

## 1. What the construction does

Write $s_2(v)$ for the number of ones in the binary representation of a nonnegative integer. For $0<c<D$ put
$$
          H(c,D,T)=s_2\left(\left\lfloor 2^T c/D\right\rfloor\right).
$$
This is the number of ones among the first $T$ binary digits of $c/D$ after the point. The length $T$ is in binary.

**Theorem.** Let $N>1$ be odd, $b$ its bit length and $0\le m<N$. In polynomial time one can construct $c$ and a power of two $w=O(b)$ such that
$$
 H(c,(2^w-1)^3,wL)
   =\frac{wL}{2}+
   \#\{0\le t<L:(x+dt)^2\equiv m\bmod N\}.                 \tag{1}
$$
Here $0\le x<N$, $1\le d\le N$ and $x+d(L-1)<N$ for positive $L$. **The numerator does not depend on $L$.** Its bit length is $O(b)$. No square root or factor is needed in the construction. At $L=0$ both sides are zero.

The special case $x=0,d=1,m=1$ gives a deterministic reduction of full factoring, including repeated factors, to prefix parity. In [note 47](47-digit-complexity.md) the unrestricted case gives a complexity classification. The distinction between these two cases matters for the original question.

## 2. A carry that contributes exactly one

Take
$$
 S=2^{3b+4},\quad A=\lceil S/N\rceil,\quad
 \Delta=4N^2,\quad g(y)=y^2+N-m,\quad P(y)=4A g(y)+S.
$$
For $0\le y<N$ write $4g(y)=Nq+r$ with $0\le r<N$. Then
$$
 P(y)=(q+1)S+z,\qquad z=rS/N+4g(y)(A-S/N).
$$
We have $1\le g(y)\le N^2$ and $S/N>\Delta$. Thus $z$ is an integer in $[0,S)$ and $z<\Delta$ exactly when $r=0$. Since $N$ is odd this is equivalent to $y^2\equiv m\bmod N$. On such a root $q$ is a multiple of four.

Suppress the argument of $P$. Consider the integer
$$
       s_2(P)-s_2(P-\Delta)-s_2(P+S)+s_2(P+S-\Delta).       \tag{2}
$$
The bits below $S$ always cancel. Off a root, neither subtraction borrows across $S$, so the high parts cancel too. On a root both subtractions borrow, and the remaining expression is
$$
       2s_2(q+1)-s_2(q)-s_2(q+2)=1,
$$
because the low two bits of $q$ are zero. The factor four and the added $S$ force this exact answer irrespective of the higher bits. A single subtraction by itself would also register unrelated lower carries.

## 3. Putting the four terms into one integer

Choose $k$ the least power of two at least $4b+16$, put $F=2^k$, $w=4k$, $B=2^w=F^4$. Use the polynomial
$$
 E(y)=P+F(F-1-P+\Delta)+F^2(F-1-P-S)+F^3(P+S-\Delta).
$$
All four coefficients in this display are valid $k$-bit words when $0\le y<N$. Indeed $P>\Delta$ and $P+S\le 8NS+2S<F$, using $A\le2S/N$ and $F\ge4096NS$. Complementing the middle two words converts the two minus signs to positive counts plus a constant. Equation (2) now says
$$
             s_2(E(y))=2k+[y^2\equiv m\bmod N].             \tag{3}
$$
Even the parity of the left side is exact.

## 4. A short rational number and a bound on all future carries

Let $e_t=E(x+dt)$, a quadratic in $t$. Write $e_0=u$, $e_1-e_0=v$, $e_2-2e_1+e_0=z'$. Sum the geometric series and its first two binomial moments, or multiply by $(B-1)^3$, to obtain
$$
   \sum_{t\ge0} e_t B^{-1-t}
   = \frac{u}{B-1}+\frac{v}{(B-1)^2}+\frac{z'}{(B-1)^3}
   = \frac{c}{(B-1)^3}.
$$
Only three evaluations are needed. They use the polynomial as an integer expression even when a future word would overflow.

**Why truncation is exact.** The coefficient of $P$ in $E$ is $(F-1)(F^2-1)>0$. Thus $E$ is positive and nondecreasing for all $y\ge0$, including after individual word bounds cease to hold. For $j\ge0$,
$$
 x+d(L+j)\le(j+2)N,\qquad
 P(x+d(L+j))+S\le16NS(j+2)^2 .
$$
The second inequality follows from $A\le2S/N$ and $g(y)\le ((j+2)^2+1)N^2$. From the displayed polynomial, $E(y)\le4F^3(P(y)+S)$ for all such $y$. Hence
$$
  0<\sum_{j\ge0}\frac{e_{L+j}}{B^{j+1}}
     \le \frac1{64}\sum_{j\ge0}(j+2)^2\,2^{-j}
     =\frac{22}{64}<1 .
$$
The same bound applies at $L=0$. In particular $0<c<(B-1)^3$. Multiplying by $B^L$ and taking the floor gives exactly the concatenation of the first $L$ words. This proves (1) using (3). It would be unsafe to assume that a growing quadratic sequence fits into fixed-width words forever.

## 5. Deterministic factoring from one fixed numerator per odd input

For each remaining odd $N$ use $x=0,d=1,m=1$. If $N$ has $s\ge2$ distinct prime divisors, it has exactly $2^s$ square roots of one modulo $N$. For each odd prime power, the gcd of $y-1$ and $y+1$ divides two, so the entire prime power must divide one of them. Each independent choice of signs gives exactly one root by the Chinese remainder theorem.

The involution $y\mapsto N-y$ has no fixed point and pairs the lower and upper halves. Thus
$$
                    [2,\lfloor N/2\rfloor]
$$
contains $2^{s-1}-1$ roots, an odd number. This fact removes the need for random isolation or a bound on the number of primes.

Maintain an interval $[l,h]$ with odd root count and the parity $p$ of the count strictly below $l$, initially $l=2$, $h=\lfloor N/2\rfloor$, $p=1$. With $u=\lfloor(l+h)/2\rfloor$ ask for
$$
                   H(c,(2^w-1)^3,w(u+1))\bmod2.
$$
The offset in (1) is even. A bit different from $p$ retains the left interval through $u$. Otherwise retain the right interval from $u+1$, whose preceding parity is again $p$. In fact **$p$ stays equal to one**. Every step keeps an odd count. The last integer $y$ is a root other than $1,N-1$, so $\gcd(y-1,N)$ is a proper factor. There are at most $b$ calls, all on the same rational number.

Strip powers of two. Use primality testing and integer roots to handle primes and perfect powers, and recurse on verified splits. An alternative is to test the starting parity, which distinguishes odd prime powers from odd integers with at least two different primes. The usual integer root and primality checks still suffice. The number of nodes is polynomial since there are at most $b$ prime factors with multiplicity. Apply [the valuation rule](01-signatures.md) to the original indices. This is a deterministic polynomial-time **oracle reduction** for all inputs, with no expansion of either central binomial coefficient by the procedure. Computing the requested parity in polynomial time remains open.

For example $N=105$ has lower-half nontrivial roots $29,34,41$. The initial interval is $[2,52]$. At $27$ the prefix has one root including $1$, so retain $[28,52]$. At $40$ the prefix has three roots including $1$, so retain $[41,52]$. Bisection reaches $41$ and $\gcd(40,105)=5$. A procedure that assumed a unique nontrivial pair would not justify this search.

## 6. Finite checks and cost

* [The count table](quadratic-counts.csv) covers every target for every odd modulus from 3 through 257. It compares 83,200 progression counts, 6,435,743 positions in all, against direct modular squaring. All exact counts matched.
* [The decision table](binary-decisions.csv) starts with every $2\le N\le2047$, including even numbers and prime powers. It records 11,374 prefix calls and 1,508 proper splits across the recursive computations. The resulting 114,686 unordered index decisions, including equal indices, agreed with an independent Pascal-triangle reference. There were 32,317 positive decisions. The explicit coefficients were confined to the small reference check.
* The digit routine used an actual integer quotient and popcount. Prefix lengths summed to 628,295,552 bits in the decision test. The description uses $O(b)$ bits, but the direct prefix may have $\Theta(bN)$ bits. These computations test the formula and the reduction, without providing a polynomial evaluation method.

The [replay guide](REPLAY.md) specifies the tests. The denominator depends only on the input bit length. Different moduli of the same size supply different numerators. This makes the restriction on the numerator particularly important.
