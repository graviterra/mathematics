# An external character removes the auxiliary ambiguity

Research derivation and finite checks • 15 December 2026

[Note 229](229-reduced-powers.md) used $N\equiv3\bmod4$. The following gives a conditional root-or-factor theorem for **either odd residue class**. The new input is a public auxiliary prime satisfying simple tests on $N$. Its role is to label the one useless involution. Varying discriminants and handling ambiguous classes have a long history, including [Schnorr and Lenstra](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984c/artc.pdf). The statement below is a direct derivation of the normalization used for these tests.

## The theorem

Let $N$ be odd. Find an odd prime $k$ with $3k<N$, $kN\equiv3\bmod4$ and Jacobi symbol $(k/N)=-1$. Write $M=kN$. Take an odd prime $r<N$ with $(-M/r)=1$ and its seed class $I$ from note 229 in discriminant $-M$. Put
$$
 T=(k,k),\qquad \delta=\frac{1-(r/N)}2,\qquad J=IT^\delta .
$$
Here $(r/N)$ denotes the Jacobi symbol. Given any positive multiple of the order of $I$, we can compute in polynomial time in the input and multiple bit lengths a proper divisor of $N$ or a square root of $rk^\delta$ modulo $N$. A nonsquare at any actual prime forces a split. In this theorem $N$ need not be squarefree.

### Why the extra involution can be recognized

The third coefficient of $T$ is $(N+k)/4>k$. It is primitive because $k\nmid N$, reduced and self-inverse. Every nonprincipal self-inverse class supplies the smaller factor $v=a$ or $2a-B$ of $M$ from the two boundaries in note 229. In particular $1<v\le\sqrt M<N$. If the gcd with $N$ is one then $v=k$. The equal-outer-coefficients boundary would give $N=2a+B\le3(2a-B)=3k$, impossible. The remaining possibility is exactly $T$. Thus it suffices to rule out this one class.

For a primitive form of discriminant $-M$, define $\chi$ to be the Jacobi symbol modulo $N$ of any represented unit. At each $p\mid N$ the form modulo $p$ is a nonzero scalar times a linear square. Indeed the discriminant vanishes there and primitivity precludes the zero form. Thus all its unit values have the same Legendre symbol there. A unit value exists on a primitive pair $(x,1)$ by choosing $x$ away from the roots at each prime by CRT. The resulting character is unchanged by equivalence. Choose equivalent representatives with leading coefficients prime to $N$ via those primitive pairs. Their composite before reduction has leading coefficient the product divided by a unit square by note 229. Hence $\chi$ is multiplicative. The proof uses the hidden primes only to establish the identity.

Now $\chi(T)=-1$ and $\chi(J)=1$, so no power of $J$ can be $T$. Moreover $J$ and $I$ have the same odd order part. If $e$ is the odd part of the supplied multiple, $J^e$ has two-power order. If nonidentity, square to the final involution and take its proper gcd. If identity, then $I^e=T^\delta$ and the reduced leading coefficient is $k^\delta$. A scalar $s$ satisfying $s^2 k^\delta\equiv r^e\bmod N$ therefore gives
$$
 z=s k^\delta r^{-(e-1)/2}\pmod N,\qquad z^2\equiv r k^\delta\pmod N.
$$

Normalization preserves an existing successful last-involution split. If the two-part of the order is at least four the last involution is unchanged. At height one a nontrivial useful involution multiplied by $T$ can become neither identity nor $T$. At height zero $\chi(I)=1$ already. Its specific benefit is to turn a return of the known factor $k$ into an opportunity for a modular root or a split while computing that root.

### Tracking the scalar through a complete reduction

The product of reduced leading coefficients can now exceed $N$. Avoid dividing at individual swaps. For an unreduced form $(a,B,c)$ with $a$ a unit modulo $N$, begin with $(u,v)=(1,B/(2a))$. Modulo $N$ the form is $a(ux+vy)^2$. Centering $B$ by subtracting $2ta$ replaces $(u,v)$ by $(u,v-tu)$. Swapping to $(c,-B,a)$ replaces it by $(v,-u)$. At the end the new leading coefficient is $a'=au^2\bmod N$. The final sign tie leaves the leading coefficient unchanged. If the final $a'$ is a nonunit, it is below $N$ and its gcd is proper. Otherwise divide the incoming scalar by $u$. This requires one inversion of the final multiplier regardless of the intermediate coefficients. The product content update of note 229 still applies. Any proper gcd encountered along the way may also be kept.

## What the tests found

On [the nine earlier stress products](class-reference.csv) take twelve admissible primes $k$ per input and the first odd splitting prime per discriminant. Use the larger [two-stage bound](235-residual.md). Of 108 trials, 90 ran out of range, 13 split and five returned roots. Three of the five roots came from cases where the uncorrected last involution returned just $k$. For example $N=386719057232310110063677$, $k=127$, $r=5$ gave
$$
 284851915608491294636522^2\equiv635\bmod N .
$$
The 13 splits cover four distinct products, including two with $N\equiv1\bmod4$. All 13 were already possible from the raw involution. None of the twelve choices split any of the five largest products. Each of the eight completed queries whose adjusted target was locally nonsquare gave a factor. The 90 missing multiples are genuine failures under these budgets.

[Small controls](class-reference-small.csv) include all 1,453 odd nonsquare composites from 15 through 4095, allowing up to three admissible references each. The 4,298 available queries all reached a residual order, yielding 3,916 splits and 382 roots under the final-leading-coefficient convention. Of the splits, 516 came from a nonunit at the end of a reduction while tracking a scalar. All 3,020 locally nonsquare targets gave a split. Of the 382 root trials, 113 **also** passed an intermediate proper gcd. Retaining these raises the number of queries with an available split to 4,029. These counts are queries, not distinct integers. A proper divisor on a prime power need not separate distinct primes.

The Jacobi condition is a public way of excluding a known obstruction. There is still no proof of a polynomial supply of suitable small primes, tractable orders, or lists that resolve every remaining component. The derivation does not require a physical external measurement. The extra reference is an arithmetic choice made using $N$ alone.
