# A sparse binomial prefix and the exact cost of inferring it from remainders

Research derivation • 14 December 2026

There is a computationally important difference between **cutting a binomial row and then grouping the terms** and **grouping the entire row**. The first operation would give an efficient route to the requested decisions if it could be performed at low cost. The second is cheap by repeated squaring. This note determines exactly what can be inferred from the second operation together with reflection, endpoints and a zero formal derivative.

## 1. The prefix

Take an odd $N>1$, let $p_0$ be its least prime divisor, and take $1\le K<2p_0$. Over $\mathbb Z/N$ set
$$
       A(X)=(1+X)^N,\qquad S_K(X)=\sum_{j=1}^{K}\binom Nj X^j .
$$
Use zero coefficients beyond degree $N$. Then
$$
                  \boxed{S_K(X)=\sum_{\substack{p\mid N\\p\le K}}(N/p)X^p.} \tag{1}
$$
Indeed $j\binom Nj=N\binom{N-1}{j-1}$ kills every coefficient at a unit position. Every nonunit position in the range is a prime $p\mid N$. There $\binom{N-1}{p-1}\equiv1\bmod p$ by the product formula, and multiplication by $N/p$ proves the coefficient identity modulo $N$. This includes arbitrary prime powers.

For any integer $x$,
$$
                   S_K(x)\equiv xS_K(1)\pmod N,
$$
since $p\mid x^p-x$. Moreover $S_K(x+Z)=x S_K(1)\bmod (N,Z^{p_0})$, by the binomial expansion at each $p$. All the ordinary input values and all short expansions at those inputs therefore contain just one scalar. That scalar is $B_N(K)-1\bmod N$ by [note 73](73-babbage-window.md). It can itself be valuable. On a semiprime at the first crossing it supplies the factors.

Grouping after the cut keeps more information. For $0\le a<s$ set
$$
                 Z_{s,a}=[X^a]\big(S_K(X)\bmod (X^s-1)\big).
$$
Then
$$
           N/\gcd(N,Z_{s,a})=
            \prod_{\substack{p\mid N,\ p\le K\\p\equiv a\bmod s}}p. \tag{2}
$$
Locally the only possibly visible summand at $p^e\parallel N$ is $N/p$, with valuation $e-1$. Consequently the zero bit of each grouped coefficient suffices for (1) of [note 75](75-babbage-recovery.md), after reversing its nonemptiness convention. The same search, small moduli, lattice and recursion recover all factors. Even the first rows with $K<p_0$ work. Formula (2) asks only for a coefficient of a prefix reduced into a ring of dimension $O(b)$. No fast general method for doing the cut is given here.

## 2. What the cheap measurements determine

Fix $N=pq$ for primes $5\le p<q$, and $d=(q-1)/2$. Consider the class of possible rows $F\in(\mathbb Z/N)[X]$ of degree $N$ satisfying
$$
             F(0)=[X^N]F=1,\qquad X^N F(1/X)=F(X),\qquad F'=0.
$$
A measurement supplies the full remainder of $F$ modulo any specified monic positive-degree polynomial. Charge the sum of the degrees. A degree-$m$ measurement includes ordinary reduction into a cyclic list of length $m$, by taking $X^m-1$. For the real row $A$ each measurement is computable in time polynomial in $m,\log N$ by binary powering.

**Theorem.** Even if the primes are given, the least total degree determining $[X^p]F$ throughout this class is exactly
$$
                         \boxed{\min\{p+1,(q-1)/2\}.}             \tag{3}
$$
The lower bound applies on the transcript of the real row and allows adaptive choices. It holds even for testing whether this coefficient is zero. For balanced growing primes the cost in this measurement model is exponential in the bit length of $N$.

**Scope.** The input to the theorem is a row known only through the listed identities and its measured remainders. In the research problem the entire powering circuit is specified. The theorem does not bound algorithms using that stronger information. With the factors given the true coefficient is already $q$ modulo $N$ by (1). The comparison with a larger class is a way to identify an insufficiency of particular identities.

## 3. Rank for arbitrary probes

Two admissible rows can differ independently on the two prime components by CRT. At $q$ the coefficient at $p$ is forced to vanish by differentiation, so fix that component. Over $\mathbb F_p$, the derivative forces differences to have exponents divisible by $p$. Every difference there has the form $H(X)^p$ with
$$
        H(X)=\sum_{i=1}^{d} c_i(X^i+X^{q-i})
             =X^d(1+X)U(X+X^{-1}),\quad \deg U<d.               \tag{4}
$$
The last description is a linear isomorphism. Its $d$ basis elements have distinct lowest powers $d,d-1,\ldots,1$ and the required reflection. The desired coefficient difference is $c_1=[Z^{d-1}]U(Z)$.

For a collection of measurements, reduce all their moduli modulo $p$. For each root $\alpha$ in an algebraic closure let $e_\alpha$ be its **maximum** multiplicity among them and $m_\alpha=\lceil e_\alpha/p\rceil$. An invisible difference requires exactly that $H$ vanish to order at least $m_\alpha$ there. The following count gives all independent conditions.

* At zero set $z=\max(0,m_0-1)$. A nonzero $H$ has order $d-\deg U$ there, so $U$ must have degree less than $d-z$.
* Map each nonzero root to $u=\alpha+\alpha^{-1}$. Except at $\alpha=\pm1$ its condition requires a root of $U$ of multiplicity at least $m_\alpha$ at $u$. Take the maximum over roots giving the same $u$.
* At $1$ use multiplicity $\lceil m_1/2\rceil$ at $u=2$. At $-1$ use $\lfloor m_{-1}/2\rfloor$ at $u=-2$. This follows from $X+X^{-1}\mp2=(X\mp1)^2/X$ and the additional factor $1+X$ in (4).

Let $t$ be the sum of the resulting required multiplicities at distinct $u$. Their monic product of linear factors $J$ with these multiplicities belongs to $\mathbb F_p[Z]$, since the requirements are invariant under Frobenius. The kernel consists exactly of multiples of $J$ with the above degree bound. Therefore
$$
 \boxed{\dim\ker=\max(0,d-z-t),\qquad
      [X^p]F\text{ is determined}\ \Longleftrightarrow\
                           z>0\ \text{or}\ t\ge d.}             \tag{5}
$$
If $z=0$ and $t<d$ the polynomial $U=Z^{d-1-t}J$ has top coefficient 1. Scaling its row difference can change the target by any amount modulo $p$ while fixing the entire transcript. In particular one can cancel the true nonzero coefficient. CRT leaves the $q$ component unchanged. For adaptive probes take the final collection on the true input. The alternative row induces the same earlier answers and therefore the same choices.

## 4. Sharpness

A positive $z$ costs at least $p+1$ degrees, and $t$ can never exceed the total degree. This proves necessity in (3). Here are witnesses attaining it.

* If $d>p$, reduction modulo $X^{p+1}$ reads the target directly.
* If $d<p$, use $X^d-2$. It has $d$ distinct nonzero roots over the algebraic closure of $\mathbb F_p$. No root is $1$ or $-1$ and no two roots are reciprocal since $2^2\ne1\bmod p$. Thus there are $d$ distinct images and $t=d$.
* If $d=p$, use $X^p-X-1$. The derivative is $-1$, and $0,1,-1$ are excluded. If both $\alpha$ and its inverse were roots then $\alpha^p=\alpha+1$ and $\alpha^{-p}=\alpha^{-1}+1$ would give $\alpha^2+\alpha+1=0$. But then $(\alpha^p)^3=1$ and $(\alpha+1)^3=(-\alpha^2)^3=-1$, impossible in odd characteristic. Again $t=d$.

These are existence witnesses at fixed $p,q$. Reconstructing the coefficient when identified amounts to linear algebra in the prime component. None of the witnesses has guaranteed polynomial degree in the bit length.

## 5. An explicit collision and an identity that breaks it

At $N=77$, $p=7$, $q=11$, the first dyadic crossing is $K=8$. Let
$$
 H(X)=X^{10}-X^9+2X^8-2X^7-2X^4+2X^3-X^2+X.
$$
This is (4) with $U(Z)=(Z-2)Z^3$. Compare the real row $A$ to $F=A-11H(X)^7$ modulo 77. They have the same endpoints, reflection, zero derivative and remainder $(69,69,17,17)$ in increasing powers modulo $X^4-1$. Yet their coefficients at 7 are 11 and 0. Their prefix sums including the constant at $K=8$ are 12 and 1. The degree-five witness $X^5-2$ distinguishes them, as predicted.

The real row obeys the extra bivariate identity
$$
               A(X+Y+XY)=A(X)A(Y).
$$
In fact this identity alone forces a monic degree-$N$ row to be the real one. Comparing coefficients of $Y^N$ gives $(1+X)^N=F(X)$. Thus the alternative row fails it. This gives a precise place to seek a stronger algorithm. Simply taking this leading coefficient recovers the original compact expression and still leaves the cut to compute.

**Evaluating the identity in small algebras.** The same bound (3) applies if each probe evaluates the unknown row at an element $u$ of any unital associative algebra free of finite rank $r$ over $\mathbb Z/N$, charging $r$ per evaluation. Indeed left multiplication by $u$ is represented by an $r$-by-$r$ matrix. Its monic characteristic polynomial annihilates the matrix by Cayley–Hamilton over the commutative base ring, hence annihilates $u$ by applying the matrix identity to the unit. This follows also by specializing the integer polynomial identity for a matrix of indeterminates. One remainder of degree $r$ thus determines that entire evaluation. Conversely the quotient by a monic polynomial is free of its degree and evaluation at the class of $X$ gives exactly the remainder.

In particular any finite list of sampled tests of the bivariate identity on commuting pairs in such algebras costs at most three row evaluations per pair. If the sum of ranks charged to the evaluations is below (3), a single alternative row can reproduce all those answers. The formal identity determines the row, yet its truth at those sampled points does not force the first coefficient within this class. An algorithm using a symbolic proof of the identity, the internal squaring steps, or arithmetic of the exponent is outside this argument.

## 6. Tests

[The prefix scan](sparse-prefix.csv) used all 1,023 odd inputs from 3 through 2047. It checked 395,004 positive-index coefficient positions, 6,138 scalar evaluations, 5,068 dyadic identities with the gcd of the true central coefficient and 155,496 grouped coefficients, including 69 classes with multiple primes.

[The rank scan](remainder-rank.csv) formed the matrix of the remainders of $X^{ip}+X^{N-ip}$ over $\mathbb F_p$. Its rank and the result of adjoining the first-coordinate row agreed with (5) for all 726 split-root systems. In 69 systems the first coefficient was determined while some others were free. The sharp witnesses worked for all 14 prime pairs. A separate enumeration of 7,965 single monic probes over $\mathbb F_5$, counted across three prime pairs, found zero recoveries among the 4,715 below the threshold. An initial implementation of the companion recurrence retained one extra coefficient. The first split-root test exposed the error. Correcting the remainder length and rerunning produced the recorded tables. [Replay details](REPLAY.md) give the parameters.
