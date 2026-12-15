# Recovering a balanced divisor from an odd-degree equation

Research derivation • 14 December 2026

Suppose the hidden integer factor occurs as a root of a polynomial whose coefficients depend on much smaller, unknown integers. An odd degree gives a useful choice. The equation for the complementary factor reverses the coefficient list and exchanges two orders of divisibility. At least one order is strictly less than half the degree. This strict inequality pays for a projected lattice calculation.

[Note 165](165-quartic-poles.md) explains how a smooth quartic through a possible cofactor produces exactly this kind of information. The degree in this note concerns a divisor over a field of auxiliary functions. It can be odd even when the original geometric curve has even degree.

## 1. What the algorithm receives

Fix degree bounds. Let $N=pq$ for distinct primes with
$$
              \sqrt{N/2}\le p,q\le\sqrt{2N}.
$$
The auxiliary variables are either one indeterminate $x$ or a pair $x,z$ on a supplied absolutely irreducible plane curve $D(x,z)=0$ over the rationals. In the first case use the field $\mathbb Q(x)$. In the second use the fraction field of $\mathbb Q[x,z]/(D)$. Write the field as $K$, and write $a$ for the unknown auxiliary point. The input includes an integer polynomial
$$
              R(a,Y)=\sum_{i=0}^d A_i(a)Y^i
$$
irreducible over $K$ as a polynomial in $Y$, with degree $d\ge1$ there and $A_0\ne0$ in $K$. Its coefficients are polynomials in the auxiliary variables. At the desired point assume
$$
             R(a,p)=0,\qquad R(a,Y)\ne0\ \text{as a polynomial}.
$$
The letter $p$ can refer to either prime. The algorithm is given neither the point nor the prime.

**Theorem.** For odd $d$ there exists $\epsilon>0$ depending only on the degree bounds such that $\|a\|_\infty\le N^\epsilon$ suffices to split $N$ deterministically in polynomial bit time. This includes polynomially long input coefficients. For even $d$ the argument works as well when the two orders in section 3 differ. No independence assumption on reduced lattice vectors is needed.

The point condition on $R(a,Y)$ matters. If every coefficient vanishes at $a$, the equation itself puts no restriction on the factor. In the application one can handle these finitely many points on the original curve separately.

## 2. Preparing the auxiliary curve

For a single variable take the integral coefficient basis $1,x,\dots,x^L$ at total degree $L$. For a plane curve take $D$ primitive of degree $e$. Use a bounded integral shear so that the coefficient of $z^e$ is nonzero. At most $e$ candidates are excluded by the highest homogeneous part. The auxiliary point is still bounded by $H=O_e(N^\epsilon)$, with $H\ge2$. As usual one can try dyadic bounds, including one within a fixed factor of the actual size.

First we may find the point directly or assume
$$
                           \|D\|_\infty\le H^{O_e(1)}.             \tag{1}
$$
Here is the compression calculation. Take the saturated integral kernel of the coefficient row of $D$ in all monomials of degree at most $e$, in dimension $h$. The vector of evaluations at $a$ has length at most $\sqrt h H^e$. LLL reduce the kernel and retain rows of length at most $2^h\sqrt h H^e$. The retained span contains the vector, by the last nonzero Gram–Schmidt index argument in [note 147](147-quotient-cuts.md). If this span has dimension less than $h-1$, a second nonproportional polynomial of degree at most $e$ vanishes at the point. Intersect with $D$ and use the nonzero specialized equation for $Y$. Otherwise the maximal minors of the retained rows give a nonzero integral multiple of the primitive row of $D$. This proves (1).

With sufficiently small $\epsilon$ the reduction of $D$ remains absolutely irreducible at both hidden primes, or a proper gcd is obtained. Here is one explicit certificate. Homogenize $D$. For every split of the degree into two positive degrees use two lists of formal coefficients for possible factors. Impose that the product coefficient vector is proportional to that of $D$ by the two-row minors. The equations are bilinear, and there is no solution over $\mathbb C$ with both coefficient vectors nonzero. Exactly as in [note 147, section 5](147-quotient-cuts.md), products of these equations with monomials fill the entire bidegree $(j,j)$ for some bounded $j$. Indeed the Nullstellensatz supplies powers of every mixed coordinate product, followed by the pigeonhole principle. The ascending open sets of tensors passing a full-rank test stabilize by Noetherianity. A nonzero full minor for each split has size $H^{O_e(1)}$. Testing it and the leading coefficient by gcd permits reduction at both primes. For a line there is no split to test.

Divide by $D$ in the variable $z$ and use the monomials $x^i z^j$ with $j<e$, $i+j\le L$. Write $B_L$ for the dimension. This gives
$$
     B_L=e(L+1)-e(e-1)/2\quad(L\ge e-1),
     \qquad B_L=L+1\quad\text{in one variable}.
$$
Reduction does not increase total degree. Its denominators are units at both primes. Clear the denominators of $R$ and remove the common integer content after reduction. All coefficient degrees in the auxiliary variables are bounded by a fixed constant $c$. A nonzero polynomial of these normal forms is nonzero in $K$.

## 3. Reversing the equation

For each nonzero coefficient block $A_i$ remove common factors of $N$ from its integer coordinates and test the residual coordinates by gcd with $N$. A proper divisor ends the calculation. Otherwise the minimum prime valuations of the block at $p$ and $q$ are equal to the same known integer $v_i$. A zero block has $v_i=+\infty$. Primitivity gives $\min_i v_i=0$. Put
$$
                      t=\min_i(i+v_i).
$$
The reverse equation is
$$
           R^*(a,Y)=N^{-t}Y^d R(a,N/Y).
$$
It is integral, irreducible over $K$ up to a nonzero scalar, and vanishes at the complementary divisor $q$. Its minimum block valuation is zero and its order is
$$
            \min_i(d-i+i+v_i-t)=d-t .
$$
This identity uses the full coefficient blocks. A cancellation at a particular hidden point does not enter it. From now on use the orientation with $t<d/2$, renaming its divisor $y$ and equation $R$. For odd $d$ such an orientation always exists. For even $d$ the equal case $t=d/2$ remains outside this proof.

## 4. A projected lattice over a function field

Choose positive integers $m>t$, $n=m+d$. Use the above normal monomials of auxiliary degree through $L$ and powers $Y^i$ through $n$. The lattice $\mathcal L$ has the block for $Y^i$ divisible by $N^{\max(0,m-i)}$. Evaluation at $(a,y)$ is therefore divisible by $y^m$. Give the block the Euclidean scale $S^i$ for $S=\lceil\sqrt{2N}\rceil$. Auxiliary monomials are left unscaled. Their evaluation cost will be charged as $H^L$.

Let $V$ be the rational subspace of rows divisible by $R$ in $K[Y]$. It is computable by symbolic polynomial division followed by clearing denominators and taking the coefficient equations in normal form. Let $\mathcal S$ be its saturated lattice in the unscaled integer coordinates. Write $B=B_L$, $h=n+1-d$, $s=\dim V$, $r=(n+1)B-s$. Then
$$
              hB-\Delta\le s\le hB,\quad
              \Delta=h(B_L-B_{L-c})=O(1),\qquad
              dB\le r\le dB+\Delta .                             \tag{2}
$$
Indeed the upper $h$ blocks with $i\ge d$ determine a multiple of $R$ uniquely. Conversely multiply by powers through $n-d$ with normal coefficients of degree through $L-c$. All these products fit and multiplication is injective.

There is a specialization caveat. To ensure every row of $V$ vanishes at the unknown point, first handle the zeros of the leading coefficient $A_d$ on the auxiliary curve by intersection and direct specialization. It is a nonzero function. At all remaining points ordinary long division uses only powers of a nonzero leading value. Thus the evaluation vector annihilates the scaled subspace.

### 4.1. A lower bound on the kernel index

We claim
$$
 [\mathcal S:\mathcal S\cap\mathcal L]\ \ge\
       N^{B(m-t)(m-t+1)/2-(m-t)\Delta}.                           \tag{3}
$$
Use unscaled lattices for this index. Fix a prime $v=p$ or $q$. Work over the localization of the integers at $v$. For a normal polynomial let its valuation be the least valuation of its coefficients. The product of two primitive normal polynomials is primitive after normal reduction because the reduction of $D$ is irreducible and its leading coefficient is a unit. Hence this is a multiplicative valuation extending to $K$ by subtraction on fractions. Its residue field embeds in the function field over $\mathbb F_v$. This also proves the assertion for an auxiliary indeterminate without $D$.

For polynomials in $Y$ both the ordinary minimum of coefficient valuations and the weighted minimum with weight $i$ at $Y^i$ are additive on products. For the latter substitute $vY$ and use the ordinary rule. If $Q\in\mathcal S$ write $Q=R U$ over $K$. The ordinary minimum for $R$ is zero, so $U$ has integral valuation coefficients, even when they are rational functions. If $v^a Q$ belongs locally to $\mathcal L$ for $0\le a<m-t$, the weighted minimum for $U$ is at least $m-t-a$. Thus $\bar U$ is divisible by $Y^{m-t-a}$ and has degree at most $n-d$.

Let $j_0$ be the smallest index with $\bar A_{j_0}\ne0$. For the reductions of these $Q$, the coefficient blocks
$$
                 j_0+m-t-a,\ldots,j_0+n-d
$$
determine the whole reduction. In fact the first nonzero term of $\bar R\bar U$ starts at $j_0$ plus the starting index of $\bar U$. This argument works for the difference of any two such reductions. Each specified block has at most $B$ dimensions over $\mathbb F_v$. The reductions span a space of dimension at most $(h-m+t+a)B$. Saturation makes the full reduction of $\mathcal S$ have dimension $s$.

In Smith coordinates for $\mathcal S\cap\mathcal L$ inside $\mathcal S$ the loss of dimension at level $a$ counts exactly the elementary exponents greater than $a$. By (2) it is at least $(m-t-a)B-\Delta$. Sum over $a$ and then use both primes to get (3). The argument uses no unproved assumption about preservation of the degree of $R$ in a finite field.

### 4.2. Volume and the strict gain

Project the scaled lattice orthogonally off the scaled space $V$. For the saturated kernel the upper-block projection of an integer basis has a nonzero $s$ by $s$ minor. Its absolute value before scaling is at least one. Scaling gives volume at least
$$
                       S^{B\sum_{i=d}^n i-n\Delta}.
$$
At most $\Delta$ of the upper coordinates have been omitted. Multiply this lower bound by (3) for the actual kernel. The projected determinant is the full determinant divided by the kernel covolume, so
$$
 \det(\pi\mathcal L)\le
 N^{B[m(m+1)-(m-t)(m-t+1)]/2+(m-t)\Delta}
 S^{B d(d-1)/2+n\Delta}.                                         \tag{4}
$$
Here $\pi\mathcal L$ denotes the scaled projection. The two volume estimates can use different coordinate blocks. One is a lattice index before scaling and the other is a lower bound for the volume of a saturated basis.

Compare (4) with $y^{mr}$ using $y\ge\sqrt{N/2}$ and $S\le3\sqrt N$. The coefficient of $\log_N$ of the available gain, ignoring constant factors, is bounded below by
$$
 B\left[m(d/2-t)+t(t-1)/2-d(d-1)/4\right]
                  -\Delta(m-t+n/2).                            \tag{5}
$$
Choose $m$ so the bracket is strictly positive. This is possible since $t<d/2$. Next choose a sufficiently large fixed $L$ so (5) is strictly positive, since $\Delta$ is bounded as $L$ grows. Call this positive lower bound $\eta$. All dimensions are now fixed. Take $\epsilon$ sufficiently small that $H^{Lr}$ costs less than $N^{\eta/2}$ up to a fixed factor, and also small enough for the auxiliary-curve certificates in section 2.

LLL gives a nonzero projected row. Its evaluation at the hidden point has absolute value bounded by
$$
    \sqrt{(n+1)B}\ H^L\,2^{(r-1)/4}\det(\pi\mathcal L)^{1/r}<y^m
$$
for all sufficiently large inputs. An integral preimage has the same evaluation and that evaluation is a multiple of $y^m$. It therefore vanishes exactly. The preimage is outside $V$, so it is coprime to the irreducible $R$ in $K[Y]$. A resultant or a cleared Bézout identity now gives a nonzero equation on the auxiliary line or curve. Recover the finitely many points, specialize $R$, and test divisors by integer division. As in [note 155](155-growing-projection.md), rational projection, lattice bases with lifts and univariate rational factorization have polynomial bit cost. All dimensions and degrees here are bounded. Bounded small inputs can be handled by trial division.

For the one-variable case a sharper estimate is available when an explicit integral pivot proves $s=h(L+1-c)$. The next examples use a different, particularly simple choice of pivots.

## 5. Direct cubic checks

The [nine examples](odd-cubics.csv) have
$$
             R(x,Y)=Y^3+A Y^2+(B+Kx)Y+N(1+D x).
$$
The coefficients were constructed so that the chosen divisor is a root at the intended integer $x$. The two coefficient polynomials in $Y$ of the expression linear in $x$ are coprime. This proves irreducibility by primitivity and degree one in $x$. Here $t=1$. The algorithm received the equation, the input, a bound $X$ for $|x|$, and lattice dimensions. It did not receive the root.

For these checks we used $n=m+1$ and a simple reduction by the monic cubic in place of orthogonal projection. Eliminate $Y^i x^j$ with $i\ge3$, $j<L$, reducing the $Y$ degree and stopping at the last auxiliary column. The retained coordinates have cardinality $3(L+1)+m-1$. Any nonzero retained row is coprime to $R$. Indeed a multiple of $R$ in the rectangle has multiplier of $x$ degree at most $L-1$, by primitivity and the nonzero $x$ coefficient. Its top $Y$ term would occupy an omitted coordinate.

The input lattice before reduction is diagonal as above. Kernel rows $N^{m-1-i}Y^i x^j R$ for $0\le i\le m-2$, $0\le j<L$ have unit pivots in its diagonal basis at $(i,j)$ in lexicographic order. Their leading pivot there comes from the constant $N$. Thus the other diagonal rows generate the entire projected lattice. The finite computation scales by $X^j(2\lfloor\sqrt N\rfloor+2)^i$ and uses the shortest returned row by coefficient 1-norm. Its own norm certifies a hit if strictly below $p^m$. These trial dimensions have their own exact checks and are not the asymptotic choices of section 4.

Seven of nine rows gave certified recoveries on inputs of 156 to 256 bits. The two rank-27 trials at 96 and 110 bits missed. The largest input used rank 48, an auxiliary bound of 128 and a hidden value 117. Its norm and required divisor had 881 and 893 bits respectively. The [replay guide](REPLAY.md) checks membership of every row in $\mathcal L+(R)$, its actual norm and its nonzero eliminating polynomial. The auxiliary ranges were small enough for direct enumeration as well. These tests check the algebra. They do not provide large-scale timing evidence.

The even-degree boundary is real for this estimate. For $Y^2-sY+N$, with $s$ an auxiliary function, $t=1=d/2$. The bracket in (5) is $-1/2$ for every $m$. This says nothing against another method. In particular a known numerical $s=p+q$ splits the input immediately. The new result needs a suitable odd-degree relation or an imbalance, and it does not supply one on every input.
