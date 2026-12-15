# When a relation among reduced forms actually gives an order

Research derivation • 15 December 2026

The [rational lift](225-rational-lift.md) used principal norms. Here the rows can be very small representatives of **nonprincipal** classes. By carrying the exponent alongside each row we can tell exactly whether a linear dependence gives information. The remaining issue is the supply of these dependences.

There is substantial precedent. See [Lemmermeyer on Šimerka, Schnorr and Shanks](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C654BEFDF97D1B2FC88623C6589ECB12/S1461157013000065a.pdf/vaclav-simerka-quadratic-forms-and-factorization.pdf), [Schnorr and Lenstra on ambiguous forms and two-stage searches](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984c/artc.pdf) and [FLINT on reduction and composition](https://flintlib.org/doc/algorithms/number-theory/binary-quadratic-forms.html). Signed factorizations of reduced powers, recovering orders and extracting factors by ambiguity all have precedents. The points to investigate here are the [adaptive choice of exponents](230-volume.md), the [exact transition in a saved walk](234-first-relation.md) and the effect of [reusing a relation](233-reuse.md). No historical priority is asserted.

## A precise convention

Let $N>3$ be odd and $N\equiv3\bmod4$. Use the invertible proper ideal class group of the quadratic order with discriminant $-N$. Write $\theta=(1+\sqrt{-N})/2$, $d=(N+1)/4$, so $\theta^2=\theta-d$. Represent a primitive form by
$$
 (a,B),\quad c=(B^2+N)/(4a),\qquad I(a,B)=(a,(B-1)/2+\theta).
$$
Use $|B|\le a\le c$ with $B\ge0$ if $|B|=a$ or $a=c$. Reduce by centering $B$ modulo $2a$ in $(-a,a]$, swapping to $(c,-B)$ if $c<a$, and using the positive sign in a tie. The inverse is obtained by negating the middle coefficient and reducing. The identity is $(1,1)$. Every reduced $a$ is at most $\sqrt{N/3}$. The number of possible pairs is bounded by $\sum_{a\le\sqrt{N/3}}(2a+1)<4N$. This generous bound suffices in what follows.

For factors $(a,B),(f,F)$, put $u=(B-1)/2$, $v=(F-1)/2$. Choose
$$
 g=\gcd(a,f,u+v+1)=xa+yf+z(u+v+1).
$$
Before reduction the product is the rational factor $g$ times the representative with
$$
 A=af/g^2,\quad w=(xav+yfu+z(uv-d))/g\bmod A,\qquad B'=2w+1 .
$$
Indeed the four product generators in the basis $1,\theta$ are $(af,0),(av,a),(fu,f),(uv-d,u+v+1)$. The last constant term is divisible by $g$ because $u^2+u+d$ is divisible by $a$ and $v\equiv-1-u\bmod g$. After division the second coordinates generate one and the lattice has index $af/g^2$ by multiplicativity of the invertible ideal norm. This gives the displayed basis. In squaring when $\gcd(a,B)=1$, the shortcut $B'=B-2a(cB^{-1}\bmod a)$ gives the unique lift of the chosen orientation to leading coefficient $a^2$.

## The two ranks

Choose an odd prime $r<N$ with $(-N/r)=1$ and an odd root $B$ of $-N$ modulo $r$. Let $I$ be its class. For positive exponents $h_i$ reduce $I^{h_i}$ to $(a_i,B_i)$. If $\gcd(a_i,N)>1$ we already have a proper divisor. Otherwise each prime of $a_i$ splits. For $p=2$ the polynomial $t^2+t+d$ has two distinct roots modulo two whenever a leading coefficient is even. At odd $p$ separability follows from $p\nmid N$.

Form a column $v_i$ of signed valuations of $a_i$. The sign at $p$ is positive if $(B_i-1)/2$ modulo $p$ is the smaller of the two roots of $t^2+t+d$ in $[0,p-1]$. The ideal has exactly the indicated orientation to the full valuation, since the offset lifts uniquely and the quotient by the ideal is cyclic with the indicated reduction of $\theta$. Opposite prime ideals multiply to $(p)$.

Write $V=[v_i]$, $h=(h_i)$ a row. For any integral $c$ with $Vc=0$ the product of the corresponding ideals with powers $c_i$ has equal exponents on each conjugate pair and is rational principal. Thus
$$
 I^{hc}=1 .
$$
Consequently the existence of a **nonzero order multiple from this signed kernel** is equivalent to
$$
 \operatorname{rank}_{\mathbb Q}\binom{V}{h}=\operatorname{rank}_{\mathbb Q}V+1 .
$$
This follows by annihilator duality and clearing denominators. A failed rank test says only that this source failed. For instance, if the first two representatives are unreduced powers needing no swap, $v_2=2v_1$ at exponents one and two gives $hc=0$.

## Getting the same kernel with gcds

Give each leading coefficient its middle coefficient and a formal unit vector at its column index. When $(t,B,f)$ meets $(u,C,g)$ with $D=\gcd(t,u)>1$, put $A=\gcd(D,(B-C)/2)$. A common prime power has either equal or conjugate offsets throughout the overlap by uniqueness of lifting. Hence $\gcd(A,D/A)=1$ and $D/A$ divides $(B+C)/2$, including the prime two. Replace the pair by
$$
 (A,C,g+f),\quad (D/A,C,g-f),\quad (u/D,C,g),\quad(t/D,B,f).
$$
Drop unit bases and zero vectors. Each collision decreases the product of active bases by at least a factor two. At termination the bases are pairwise coprime. The signed prime matrix factors as $V=QC$ where $C$ contains the resulting formal rows and the columns of $Q$ have disjoint nonempty supports with signed prime multiplicities. Hence $Q$ is injective over the rationals. The same kernel and the same rank increment can be computed without factoring the leading coefficients. Each surviving base divides some original leading coefficient. The operations count multiplicities of original prime occurrences with signs, so the entry sizes are polynomial in the input list.

## What one order multiple buys

Let $E=|hc|>0$, $E=2^j e$ with $e$ odd. Compute $I^e$ by binary powering and carry a scalar $s$ alongside each representative of $I^t$, with
$$
 s^2 a\equiv r^t\pmod N.
$$
Begin before seed reduction with $s=1$. On a product multiply the scalars and $g$ above. Centering has no effect. A swap multiplies $s$ by $B/(2c)$, since $B^2\equiv4ac\bmod N$. If a required denominator is a nonunit, take its gcd with $N$. A swap has $c<a$, the initial seed is smaller than $N$, and the unreduced product of reduced inputs has leading coefficient at most $N/3$. The gcd is proper. The invariant also ensures every reduced leading coefficient on this path is a unit unless a split has already been found.

If $I^e=1$, the residue $s r^{-(e-1)/2}$ squares to $r$ modulo $N$. Otherwise square until first reaching the identity, within $j$ steps. Its predecessor is a nonidentity self-inverse class. Uniqueness of reduction forces $B=a$ or $a=c$ since $B$ is odd. In the first case $N=a(4c-a)$ and in the second $N=(2a-B)(2a+B)$. The first factors exceed one and are proper because $a>1$, $0<B\le a$ on these boundaries.

**Conclusion.** One nonzero multiple returns a proper divisor or a modular square root. If $r$ is a nonsquare at any prime of $N$, a divisor is forced. The proof does not require squarefreeness. It does require this discriminant convention. In discriminant $-4N$ an ambiguous form can give a useless factor supported at two. All bit costs after the list is supplied are polynomial in its bit size, using ordinary exact linear algebra, binary powering and quadratic form reduction.
