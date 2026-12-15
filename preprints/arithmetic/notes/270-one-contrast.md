# One ordinary divisor sum for one exact directional mass

Research derivation and finite checks • 15 December 2026

The mass in [note 196](196-interval-masses.md) is $H=\prod_{\chi(p)=0}p^{e_p}$ for a public additive label $\chi$ on products with values in $\mathbb Z/m$, where $m$ is an odd prime. For the original direction $z$, take $\chi(u)=z\cdot L(u)$. **One scalar residue suffices per direction.** The construction works with arbitrary prime multiplicities, including multiples of $m$. It uses ordinary divisors with no coprimality, primality, or squarefree constraint.

The remaining problem is the cost of evaluating the scalar. The formula makes the weight and modulus explicit and keeps their bit lengths polynomial. The direct tests here still enumerate divisors.

## 1. The scalar

Remove the known power of three first and contribute it to the target by its prime label. Call the remaining integer $N$, returning immediately if it is one. Write $b$ for its bit length. Choose $R=3^s$ to be the first power exceeding $2N^{3m}$ and put $k=2R/3$. The input to the decoder is just the least nonnegative residue
$$
 \boxed{\displaystyle
 S=\sum_{d\mid N^m} \big([\chi(d)=0]-[\chi(d)=1]\big)d^k
                       \pmod {R^2}.}                                      \tag{1}
$$
Both $N^m$ and the exponent have $O(mb)$ bits. Each summand is computable by repeated squaring. Raising the input to the label order forces each nonzero label to go through a whole number of cycles followed by one extra visit to zero.

To read the first part of the answer take $C=S\bmod R$. In fact
$$
            C=\prod_{\chi(p)=0}(me_p+1)=\tau(H^m).
$$
For each miss let $j_p$ be the representative in $1,\ldots,m-1$ of $\chi(p)^{-1}$. The second part of the answer gives the **positive integer**
$$
       X=\prod_{\chi(p)=0} (p^{e_p})^m
            \prod_{\chi(p)\ne0} (p^{e_p})^{2(m-j_p)}.                   \tag{2}
$$
At a hit the exponent in units of a maximal prime power is odd. At every miss it is even. Thus we can read $H$ from $X$ without decomposing either integer. Set
$$
    P=N^m,\quad d_0=\gcd(P,X),\quad Y=(P/d_0)(X/d_0),\qquad
                  H=N/\gcd(N,Y^b).
$$
The support of $Y$ consists of exactly the misses, and $b$ is enough to saturate their exponents.

## 2. Why the contrast isolates one contribution at a time

Write $w(a)=[a=0]-[a=1]$. For the proof define
$$
 D=\sum_{d\mid N^m}w(\chi(d)),\qquad
 A_p=\sum_{d\mid N^m}w(\chi(d))\,\nu_p(d).
$$
A hit of exponent $e$ contributes $me+1$ copies of zero. A miss contributes $e$ complete cycles and a single zero. Every complete cycle averages the contrast to zero irrespective of other labels. Therefore $D=C$ as claimed, and $C\le N^m$.

To find $A_p$, mark one prime and sum all other exponents first. If the marked prime is a hit, we get
$$
               A_p=C\cdot\frac{me_p}{2}.
$$
If it is a miss, each other miss contributes its one extra zero and each hit contributes its full count. At the marked prime put $e=e_p$. The exponents with label zero are $0,m,\ldots,em$. Those with label one are $j_p,j_p+m,\ldots,j_p+(e-1)m$. Their sums differ by $e(m-j_p)$. Thus
$$
               A_p=C e_p(m-j_p).
$$
In particular $2A_p=C\nu_p(X)$ for **every** prime. No approximation or independence assumption is used. A multiplicative version is
$$
               \frac{\prod_{d\mid N^m,\ \chi(d)=0} d^2}
                    {\prod_{d\mid N^m,\ \chi(d)=1} d^2}=X^C .
$$
The exponent $C$ can be large. The next calculation avoids forming either product.

## 3. Reading both answers from one residue

For a unit at three define $\lambda(u)=((u^k-1)/R)\bmod R$, using $u^k$ modulo $R^2$ in the computation. Since $u^2=1\bmod3$, successive cubing proves $u^k=1\bmod R$. Multiplying two such expressions shows $\lambda$ is additive on products. The two base-$R$ digits of (1) therefore satisfy
$$
      S\bmod R=C,\qquad 2\lfloor S/R\rfloor=C\lambda(X)\bmod R .
$$
It is essential to account for a nonunit $C$. Put $g=\gcd(C,R)$, $Q=R/g$, and $B=2\lfloor S/R\rfloor$. Divide the integer $B$ by $g$ before any modular inversion. Compute
$$
                  a=(B/g)\big((C/g)\lambda(4)\big)^{-1}\bmod Q .
$$
Here $\lambda(4)$ is a unit by $\nu_3(4^{2\cdot3^{s-1}}-1)=s$. As in [note 269](269-ternary-pairs.md), powers of four give all units congruent to one modulo three. Additivity then identifies $X$ up to sign with $4^a$ modulo $3Q$. More explicitly take the logarithm of the normalized sign of $X$ modulo $3R$, apply $\lambda$, and reduce the exponent modulo $Q$. Since $Q\ge R/C>2N^{2m}$ and $X\le N^{2m}$, the smaller positive representative of $\pm4^a$ is exactly (2). All these steps take polynomial time in $b,m$.

## 4. Small example

Take $N=7\cdot13=91$, $m=5$, with the logs modulo $11,31,41$ of [note 196](196-interval-masses.md) and direction $(0,3,4)$. The rows of 7 and 13 are $(2,3,4)$ and $(1,1,1)$, giving $\chi(7)=0$ and $\chi(13)=2$. There are 36 divisors of $91^5$. The zero class contains twelve of them and the one class contains six. Directly summing (1) at $s=63$ gives
$$
 S=830306059537350005359348539186373925534366172099522204854268
   =6+725436093996520303305805979106\cdot 3^{63}.
$$
Here $C=6$ and the division loses one ternary digit. The inverse of two modulo five is three. The decoder gives $X=480024727=7^5 13^4$ while $P=7^5 13^5$, leaving $Y=13$ and $H=7$.

For composite orders the complete-cycle argument can fail when a nonzero label generates a proper subgroup. [Note 271](271-cyclic-filter.md) constructs a weight that cancels every such subgroup and distinguishes all labels except one pair of order at most two.

## 5. Tests and unresolved cost

The [direct calculation](one-contrast.csv) generated divisors of $N^5$ from the ordinary divisors of $N$ before doing any reference factorization. The 4,688 inputs gave 714,293 divisor visits and 145,328 directional queries. Every count, decoded integer and mass matched an independent prime formula. There were 42,011 proper masses and 45,078 nonunit counts. On 77 inputs some prime exponent was divisible by five. On 161 inputs some exponent plus one was divisible by five. Neither phenomenon requires an exception to the formula.

A [second check](contrast-controls.csv) used 38 constructed products through 142 bits. With supplied factors it generated (1) by cyclic convolution of local power tables and checked all 1,178 masses against the independent paired-moment decoder. The twelve-block input would have 2,176,782,336 ordinary divisors after taking the fifth power. Convolution used the supplied factorization to avoid visiting them.

Once $H_z$ is recovered, [the product identities of note 196](196-interval-masses.md) give the exact unconditioned and plane means and their contrast. This replaces the search for the averages by a particular weighted divisor sum. The power $k$ is short in binary and the label has small period. Neither fact supplies an efficient summation over the divisors of a binary input.
