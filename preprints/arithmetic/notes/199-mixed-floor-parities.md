# Ordinary nonunit parities can detect hits even after dense collisions

Research derivation • 15 December 2026

[Note 65](65-small-grid-factoring.md) used ordinary nonunits for a sparse list of squarefree divisors. The list can be exponentially long. Here is a way to keep all collisions and still obtain the exact bit in [note 192](192-period-gap.md). The conversion to a hit is unconditional. The subsequent conversion of hits to **all** factors uses the prime supply hypothesis of notes 191–192.

## 1. What a zero in a small ring says

Let $N>1$ be odd, let $f>1$ be odd squarefree with $\gcd(f,N)=1$, and let $\chi:(\mathbb Z/f)^\times\to\mathbb F_\ell$ be an additive character of odd prime order, using additive notation for the target. In the binary ring $\mathbb F_2[T]/\Phi_\ell(T)$ form
$$
 U_\chi=\sum_{d\mid\operatorname{rad}(N)} T^{\chi(d)}
       =\prod_{p\mid N}(1+T^{\chi(p)}).
$$
Then
$$
 U_\chi=0\ \Longleftrightarrow\ \exists p\mid N:\chi(p)=0 .
$$
A hit gives the zero factor $1+1$. Without a hit each factor is a unit since no primitive $\ell$th root can have its nonzero power of exponent below $\ell$ equal to one. Irreducibility of $\Phi_\ell$ over the binary field is unnecessary. The element is always either zero or a unit.

The exponent is unchanged by sign because $\chi(-1)=0$. Thus we need only the parities of counts of squarefree divisors in the classes $\{\pm u\}$ modulo $f$. Even when every class count cancels, we have an answer. For $N=391$ and $f=11$, the squarefree divisors are $1,17,23,391$. Their signed classes are $1,5,1,5$. The empty parity table certifies a hit for the order-five quotient. Indeed $23=1\bmod11$.

## 2. Getting the classes from the ordinary nonunit filter

For $0<x<N$ define $B(x)=[\gcd(x,N)=1]$. Over the binary field it equals $\sum_{d\mid\gcd(x,N),\,d\ {\rm squarefree}}1$. This is the even-total case of [note 64](64-small-grid-inversion.md), since $2^{\omega(N)}$ is even. Given
$$
 \sum_{0<x<N,\ \gcd(x,N)>1}\left\lfloor ax/D\right\rfloor\bmod2
$$
one obtains the analogous sum with weight $B$ by adding the unrestricted floor sum from the Euclidean recursion in [note 59](59-gauss-lift.md).

The next extension of note 64 permits a product of conductor primes in place of a single prime. Let $s=\max_{r\mid f,\ r\ {\rm prime}}2^{\nu_2(r-1)}$, let $n_0$ be the least power of two at least $f$, and take
$$
 L=32s n_0,\qquad D=Lf,\qquad M=L/4,\qquad W=M/2 .
$$
Then $D<64f^3$. All odd $1\le a<2D$ suffice. The following gives the modifications to the two linear inversions in note 64. They work for arbitrary even-total divisor coefficients $c_d$ as there. In particular they apply to the squarefree coefficients above.

### Precision lemma

In section 2 of note 64 allow any finite abelian second group $H$ whose 2-primary part has exponent dividing $s$. Keep the first cyclic length $n$ a power of two and $\delta=1+T_0$ for its generator $T_0$. If the kernel folded to length $n_0$ has rows spanning the group algebra of $H$, one recovers the unknown array modulo $\delta^{n-s(n_0-1)}$ whenever this exponent is positive.

Indeed split the odd part over a splitting field. In each component the augmentation $k$ of the kernel $K$ in the 2-primary variables has $\delta$-order at most $n_0-1$ by the row span. Raising to the $s$th power sends every 2-primary group element to the identity and distributes over addition, so $K^s=k^s$. If $KA=0$ then $k^s A=0$, giving the asserted divisibility for every coefficient. Linear elimination over the original field suffices.

### First inversion

For every nontrivial divisor $m\mid f$ use denominator $Lm$, available by multiplying numerators by the odd integer $f/m$. For odd $a<Lm$ add the two answers at numerators $a$ and $a+Lm/2$. As in note 64 this gives a common constant plus the weighted sum over odd $x$ of $b_{Lm}(ax)$, the indicator of the upper half of the least residue.

Fix $v$ odd modulo $L$ and $c$ a unit modulo $m$. For a subset $S$ of the primes of $m$, let $c_S$ agree with $c$ on $S$ and be zero on all other components. Use the sum over all subsets of the differences just described at $a=\operatorname{CRT}(v,c_S)$ modulo $(L,m)$. The common constant vanishes. Whenever $x$ is not a unit modulo $m$, two masks differing at a vanishing coordinate give the same term and cancel. On the remaining positions the correlation kernel is
$$
 K_L(u,r)=\sum_S b_{Lm}(\operatorname{CRT}(u,r_S)),\qquad r\in(\mathbb Z/m)^\times.
$$
Changing $u$ by $L/2$ toggles every term, as does changing both signs. The even number of masks cancels these toggles. The first cyclic coordinate, normalized by $u=1\bmod4$, has length $L/8$ with generator 5. Folding to half length gives $K_{L/2}$ since the CRT increment at $u+L/4$ is a common signed quarter of $Lm$ for every mask. The possible additive constants cancel.

At $L_0=8n_0$ the representatives $0<u<L_0/2$ with $u=1\bmod4$ cover every residue modulo $m$. Before masking, the rows are translates of the interval of length $(m-1)/2$ on the additive residue group, in a coordinate scaled by $L_0^{-1}$. Neighboring translates differ at two endpoints whose separation generates that group since $\gcd((m-1)/2,m)=1$. They span at least the even-weight subspace. The map
$$
 h\longmapsto\left(\sum_S h(r_S)\right)_{r\in(\mathbb Z/m)^\times}
$$
kills constants and is onto by extending functions on units by zero on nonunits. As $m$ is odd, the even-weight subspace together with constants is the full space. Thus the folded kernel rows span the entire required space.

The precision is at least $L/8-s(n_0-1)\ge M/4$. This gives the signed counts modulo $(M,m)$ on the unit coordinates of $m$, marginalizing over the others. The pure dyadic marginal comes from the $5v,v$ difference of note 64, section 3. To specify a residue with some zero coordinates, start with the unit marginal on its nonzero coordinates. Exclude nonzero extensions on the other coordinates by inclusion-exclusion over subsets, summing over all unit extensions. The same dyadic representative $u=1\bmod4$ is used throughout, so the signs remain coherent. This recovers every signed count at $(M,f)$.

### Second inversion

Use $\mathcal A=\mathbb F_2[Z]/\Phi_f(Z)$ and $X=ZV$ with $V^M=1$. The powers $Z^a$ indexed by units modulo $f$ form a basis. For a prime conductor this follows by multiplying the usual basis by $Z$. For squarefree $f$, tensor the prime bases using the powers $Z^{f/r}$ of order $r$. Their subalgebras generate $Z$ by Bézout and the dimensions multiply to $\varphi(f)$. CRT identifies the resulting exponents with the units. Squaring on $\mathcal A$ is an automorphism since $f$ is odd.

For $A(X)=\sum_{d\mid N}c_d/(1+X^d)$ all denominators are units because $d$ is prime to $f$. The numerator cancellation from section 4 of note 64 gives
$$
 B(X)+B(X^{-1})=(X^N+X^{-N})A(X),\qquad B(X)=\sum_{0<x<N} B(x)X^x .
$$
Here for general coefficients $B(x)=\sum_{d\mid\gcd(x,N)}c_d$. The odd part in $V$ on the left is known from the signed counts. The prefactor is odd in $V$ and invertible since $f\nmid 2NM$. The even part of $A$ is $A^2$. Dividing and halving exponents as in note 64 gives $A$ modulo $V^W-1$.

Pair the coefficients at $V^x,V^{-x}$ for odd $x$. The second convolution has first length $W/4=s n_0$ and second group $(\mathbb Z/f)^\times/\{\pm1\}$. Its 2-primary exponent divides $s$ and need not divide $s/2$. This is why the sufficient $L$ above was doubled. The kernel
$$
 J_W(j;Z)=\frac{Z^j+Z^{W-j}}{1+Z^W}
$$
folds to $J_{W/2}$ exactly as in section 5 of note 64. At $W_0=4n_0$ put $h=W_0/2$. The odd $0<j<h$ cover all residues modulo $f$. The rows are $(Z^{j-h}+Z^{h-j})/(Z^h+Z^{-h})$. The denominator is a common invariant unit and the numerators include every $Z^a+Z^{-a}$ for unit $a$. By the basis above these span the sign-invariant subspace. The precision lemma gives at least $s$ coefficients, so in particular we recover the constant in $\delta$, the sum over the entire first coordinate. This is exactly the desired list of divisor parities up to sign modulo $f$.

The same reasoning applies to the formal columns $d,m_d$ of [note 66](66-small-grid-audit.md) since it uses only $dm_d=N\bmod4D$, the unit conditions and the known total. This permits shorter directly certified denominators. The arrays are polynomial in $f$, including the masks since $2^{\omega(f)}\le f$.

## 3. Scope and evidence

[The parity experiments](mixed-floor-parities.csv) covered eleven tables, with single conductors and products $7\cdot13$ and $7\cdot19$. Using the synthetic-column method, 912 actual nonunit readings recovered the signed squarefree lists and all 23 normalized hit decisions, including eight positive ones. A preliminary test at $N=391,f=105$ did not produce a full certificate for $L=2,4,8,16,32$. This is not a counterexample to the much larger sufficient bound. Three-prime conductors are covered by the proof and were not verified end to end in this experiment.

Under the explicit prime supply of [note 191](191-cyclotomic-growth.md), [note 192](192-period-gap.md) needs only these hits at conductors of up to three primes to recover every factor, hence every mass and average. No sparsity restriction on the number of squarefree divisors remains in this direction. Conversely, with a supplied factorization, the residue parities of all squarefree divisors modulo $4D$ can be accumulated by starting at residue one and adding a multiplicative translate by each distinct prime in turn. To evaluate the original floor sums in this reverse direction choose $D$ coprime to $N$, as above, and use the column formula of note 66 followed by the unrestricted floor sum. This also avoids enumerating subsets.

The unresolved part is obtaining the nonunit sums cheaply from $N$ itself. The finite supplier scanned positions. The algebra explains which information survives that scan.
