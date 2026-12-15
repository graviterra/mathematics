# Choosing exponents so the first dependence cannot cancel

Research derivation • 15 December 2026

[Note 229](229-reduced-powers.md) separates two questions. Does any signed valuation dependence occur? If one occurs, is its exponent sum nonzero? The construction here removes the second uncertainty, even when the coordinate system is repeatedly refined by gcds. It does not guarantee the first event.

## A general volume bound

Suppose a query at any positive integer $h$ gives an integral column $v(h)$ with Euclidean norm at most $b\ge2$. A filter may reject queries. For a reduced leading coefficient this bound follows from $\|v\|_2\le\|v\|_1\le\log_2 a<b$, with $b$ the bit length of $N$. Assume $m$ accepted columns are independent, with matrix $V$, exponent column $e$ and Gram matrix $G=V^\top V$. Put
$$
 \Delta=\sqrt{\det G},\qquad X=\sqrt{\det(G+ee^\top)}.
$$
Empty volumes are one. The minimum Euclidean norm solution of $V^\top\lambda=e$ is $\lambda=VG^{-1}e$. By the determinant lemma
$$
 X/\Delta=\sqrt{1+\|\lambda\|_2^2}.
$$
Choose $h>bX/\Delta$. If the next accepted $v$ is dependent, write $v=Vc$. Then
$$
 |e^\top c|=|\lambda^\top v|\le b\|\lambda\|_2<h .
$$
Clearing denominators gives a dependence with nonzero exponent. The first dependent column ends the search. No independence of the oracle answers, distribution of the primes or randomness of the powers was used.

## A schedule with few squarings

Maintain the integer upper bound $U\ge X$ starting at one. Starting with $h=1$ or the last accepted exponent, double until
$$
 h^2\det G>b^2 U^2.
$$
A rejection can now be followed by $h\gets h+1$. The bound continues to hold. If the new column is accepted and independent, update using the **old** volume
$$
 U'\gets b U+h\lceil\Delta\rceil .
$$
For a proof, append $(v,h)=(v,0)+(0,h)$ to the previous lifted columns. By multilinearity and the triangle inequality for the exterior product the new volume is at most $bX+h\Delta$. The second summand uses exactly the horizontal volume, since wedging with the vertical unit vector kills all earlier vertical components. This proves the upper bound.

At a restart the previous exponent is at most $b\|\lambda\|_2$, and the empty case starts at one. If $k$ rejections precede the hit, the first passing double and the increments give $h\le 2bU/\Delta+k$. As $1\le\Delta\le X\le U$, this gives
$$
 U'\le (5b+2k)U.
$$
After $m$ independent hits and $K$ total rejections,
$$
 \log_2 U\le m\log_2(5b)+\frac{2K}{5b\ln 2}.
$$
The exponent only increases. Thus through the next query the total number of doublings is $O((m+1)\log b+K/b+\log(K+1))$. Including rejected increments the group operation count for generation is $O((m+1)\log b+K)$. An integer dependence on the first dependent column can be chosen with coefficients bounded by $b^m$ by selecting independent rows and using signed maximal minors and Hadamard's inequality. Readout by [note 229](229-reduced-powers.md) therefore also uses polynomially many bits. The determinant and elimination work is additional. These are group operation bounds, with no assertion of a matching bit cost.

If support is confined to $s$ known primes, at most $s+1$ hits are needed. This is a conditional polynomial algorithm when a suitable seed and enough hits are found within a polynomial budget. [Actual rejection counts](231-filtered.md) are essential.

## An evolving coordinate system

On unfiltered gcd coordinates $V=QC$ from note 229, each column of $Q$ has norm between one and $b$ and the supports are disjoint. Let $\mu$ be the minimum norm solution of $C^\top\mu=e$. Pulling back $\lambda$ by $Q^\top$ shows $\|\mu\|\le b\|\lambda\|$. Conversely $Q(Q^\top Q)^{-1}\mu$ is a feasible solution in prime coordinates with norm at most $\|\mu\|$. Hence
$$
 X/\Delta\ \le\ X_C/\Delta_C\ \le\ bX/\Delta ,
$$
where the subscript means volumes computed with $C$. We can use the first power of two above $bX_C/\Delta_C$ with exact integer determinant comparisons. The next column can split old atoms without invalidating this bound because it refers to the fixed prime space. The true lifted volume then grows by at most $b+2b^2$ per accepted column. The total through $m$ queries is $O(m\log b)$ squarings. This schedule needs no prime factorizations of the leading coefficients.

For a simpler fixed schedule with a cap of $m$ columns take $s=\operatorname{bitlength}(b^m)$ and powers $2^{is}$ for $0\le i<m$. In a primitive first dependence every coefficient has absolute value below $2^s$. Dividing by the lowest power present and reducing modulo $2^s$ proves noncancellation. This costs $O(m^2\log b)$ squarings. [The finite comparison](232-unfiltered.md) illustrates why fewer group operations do not necessarily mean a higher success rate.
