# A universal binary signature for an odd divisor

## Problem and conventions

For an integer $N\ge 2$ put $b=\lfloor\log_2 N\rfloor+1$ and $M=2^b$. For $1\le j\le b$ write

$$
 C_j=[X^0](X+X^{-1})^{2^j}=\binom{2^j}{2^{j-1}}.
$$

The decision problem asks for the bit $[N\mid C_iC_j]$. Equal indices are allowed. The complexity target is a uniform classical algorithm using $\operatorname{poly}(b)$ bit operations with no factorization supplied. The circuit producing the Laurent polynomial is short. Its constant coefficient has exponentially many bits when $j$ is near $b$. Computing the coefficient as an integer and then reducing it fails this complexity target.

This note gives the exact decoding step. The query itself remains open in general.

## Local digits

For a prime $p$ let $\nu_p$ denote exponent of divisibility. By [Legendre's factorial valuation formula](https://www.numdam.org/article/CCIRM_2017__5_1_A2_0.pdf), or just counting multiples of successive powers of $p$ in a factorial,

$$
 \nu_p(C_j)=\sum_{h\ge1}
 \left(\left\lfloor \frac{2^j}{p^h}\right\rfloor
 -2\left\lfloor \frac{2^{j-1}}{p^h}\right\rfloor\right).
$$

Each summand is the parity of $\lfloor 2^j/p^h\rfloor$. It is exactly digit $j$ after the binary point of $1/p^h$, using the terminating convention. Thus the word of bits $[p\mid C_j]$ in order $j=1,\ldots,b$, read most significant bit first, is the integer

$$
 D_p=\bigvee_{h\ge 1}\left\lfloor M/p^h\right\rfloor ,
$$

where $\vee$ is bitwise OR. This formula also defines $D_d$ formally for any integer $d>1$.

With a supplied prime factorization, compare $\nu_p(C_i)+\nu_p(C_j)$ to the exponent of each $p$ in $N$. The calculations need at most $b$ powers per prime and only integers with $O(b)$ bits. For $p=2$ the valuation of each coefficient is one. An even input can therefore be handled by rejecting if $\nu_2(N)>2$ and testing the odd part otherwise, retaining the original indices.

## Exact decoding lemma

Suppose $d>1$ is an odd divisor of $N$. For $D=D_d$ define

$$
 A(D)=\text{least odd integer at least }M/(D+1),\qquad
 B(D)=\left\lfloor\frac{N}{\lceil ND/M\rceil}\right\rfloor .
$$

Then $d=\max(A(D),B(D))$. In particular distinct odd divisors have distinct words, and larger divisors have strictly smaller words in lexicographic order.

**Proof.** We always have $D\ge\lfloor M/d\rfloor$, so $M/(D+1)<d$ and $A(D)\le d$. Also $ND/M>N/d-N/M>N/d-1$. The integer $N/d$ is therefore at most $\lceil ND/M\rceil$, giving $B(D)\le d$.

If $d^2>M$, then $D=\lfloor M/d\rfloor$ and $ND/M\le N/d$. Hence $B(D)=d$.

Otherwise let $L=\lfloor M/d^2\rfloor\ge1$ and let $U$ be the least power of two strictly exceeding $L$. All terms with $h\ge2$ have OR at most $U-1$. Since $U\le2L$,

$$
 D+1\le \lfloor M/d\rfloor+2L\le M/d+2M/d^2.
$$

It follows that $M/(D+1)\ge d^2/(d+2)>d-2$. Hence $A(D)=d$. Both functions are nonincreasing in $D$, proving the ordering statement as well. $\square$

## Products of two coefficients on a semiprime

Suppose $N=pq$ with distinct odd primes. Write $S_p=\{j:p\mid C_j\}$, and define $S_q$ similarly. Query the diagonal $i=j$ to identify $T=S_p\cap S_q$. On the remaining indices put an edge between distinct $i,j$ when $N\mid C_iC_j$.

This graph has all edges between $S_p\setminus T$ and $S_q\setminus T$, and no other edges. If there are no edges one of those sets is empty. Then $T$ itself is a full signature. Otherwise choose any vertex with a neighbor. Its neighbors together with $T$ form a full signature. The decoder returns a divisor of $N$.

This is a deterministic nonadaptive reduction using at most $b(b+1)/2$ queries. The input modulus never changes. With the factorization in hand the local digit formula answers all the queries. Thus on distinct odd semiprimes the two tasks are equivalent under deterministic polynomial-time Turing reductions. A square of a prime can be detected by integer square root. Extending the reverse reduction to unrestricted numbers of distinct primes requires a separate argument.

## An oracle for arbitrary selected products

For comparison, suppose a different oracle answers

$$
 Z(I)=\left[N\mid\left(\prod_{j\in I}C_j\right)^b\right].
$$

For odd $N>1$, a negative answer says that a single prime divisor has a zero at every position in $I$. Maintain a set of forced zeros, initially empty. At each position in order, add it provisionally. If the answer is negative retain it and output zero. Otherwise undo that addition and output one. The surviving primes after each step are exactly those realizing the least prefix. By the decoding lemma, after $b$ queries this gives the largest prime factor. Repetition factors the full input.

The quantifiers matter. One prime must survive *all* the retained constraints. This is the same logical issue as the common-realization condition for joint observations in the TetraStereo research. No chemical assumption enters the arithmetic proof.

## Example

For $N=315$ and $M=512$ the prime words are

| Prime | Word |
|---:|:---|
| 3 | 010111110 |
| 5 | 001110110 |
| 7 | 001001011 |

The last word is $75$, the OR of $73,10,1$. The odd ceiling of $512/76$ is $7$. The second decoder returns $6$. Their maximum gives $7$.

## Complexity boundary

The identity for $\nu_p$ is an efficient algorithm **given** $p$. Using it on unknown factors would assume the desired information. The equivalence on semiprimes neither rules out an efficient classical decision algorithm nor supplies one.
