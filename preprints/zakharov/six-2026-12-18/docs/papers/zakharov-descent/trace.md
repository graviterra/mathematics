# A trace restriction on prime-field configurations

[Dimension-six descent](README.md) · [Formalization ledger](FORMALIZATION.md) · [Earlier repeated-sum interpolation argument in dimension five](https://github.com/graviterra/mathematics/blob/7d6dba161665e5fdfc303938e7ca952d15c2d297/preprints/zakharov/reflections-2026-12-16/general/GlobalInterpolation.md)

**Formal status.** Lean proves the [cardinality congruence](../../../TetraStereo/Combinatorics/ZakharovSixTrace.lean) and [its transfer, including the dimension-six quintic test](../../../TetraStereo/Combinatorics/ZakharovSixMoments.lean). The additional interpolation, coverage, repeated-sum and quadric results below are written arguments. These are necessary conditions. Existence of a rational replacement remains open.

## A single point per slot

Let $p$ be a prime and let $S$ be a nonempty finite subset of $\mathbb F_p^d$, with $d\ge1$. Assume $S$ is *hollow at $p$*, meaning that a list of $p$ points of $S$ with sum zero must be constant. Repetitions are allowed. Write $E_t(S)$ for the space of functions on $S$ obtained by evaluating polynomials of total degree at most $t$ over $\mathbb F_p$. Put $E_{-1}(S)=0$.

**Theorem.** If $E_{d-1}(S)$ is a proper subspace of all functions on $S$, then
$$
                        |S|\equiv 2^d\pmod p.
$$
The space of weights annihilating $E_{d-1}(S)$ has dimension one, and each nonzero such weight is nonzero at every point. Moreover $E_d(S)$ is the entire function space.

**Proof.** Choose a nonzero weight $h:S\to\mathbb F_p$ with
$\sum_{x\in S}h(x)P(x)=0$ for all polynomials $P$ of degree less than $d$.
Write
$$
       D(z)=\prod_{j=1}^d (1-z_j^{p-1}).
$$
It is the indicator of zero on $\mathbb F_p^d$. For $c\in\mathbb F_p$ and $y\in\mathbb F_p^d$ consider
$$
 Z(c,y)=\sum_{x_1,\ldots,x_{p-1}\in S}
   \left(\prod_{i=1}^{p-1}h(x_i)\right)
   D\left(c x_1+\sum_{i=2}^{p-1}x_i+y\right).
$$
In the polynomial expansion every monomial of degree less than $d$ in any one slot vanishes after weighted summation in that slot. The total degree in the slots and $y$ is at most $d(p-1)$. Every surviving monomial therefore has degree exactly $d$ in each slot and degree zero in $y$. The first slot contributes a factor $c^d$. Consequently
$$
                    Z(c,y)=c^d Z(1,0).
$$
For $x\in S$, hollowness gives $Z(1,x)=h(x)^{p-1}$. At a point of nonzero weight this is one. Thus $Z(1,0)=1$ and every weight value is nonzero. Evaluation at any point is injective on the annihilator, which proves the dimension assertion. If $h$ also annihilated degree $d$, the same expansion would give $Z(1,0)=0$. This proves the assertion about $E_d(S)$ by finite-dimensional duality.

Finally $Z(2,0)$ counts a zero sum with $x_1$ entered twice. Hollowness forces all its terms to coincide, so
$$
                     2^d=Z(2,0)=\sum_{x\in S} h(x)^{p-1}=|S|
                     \qquad\text{in }\mathbb F_p.
$$
This includes $p=2$, where the doubled slot is the only slot. $\square$

### Consequences on every affine flat

Let $T\subseteq S$ lie in an affine flat $A$ of dimension $r\ge1$. Affine coordinates on $A$ preserve hollowness because each translation contributes $p$ copies of its offset. If $E_{r-1}(T)$ is deficient in these coordinates, extend an annihilating weight by zero to $S\cap A$. The full-support assertion forces $T=S\cap A$ and $|T|\equiv2^r\pmod p$. In particular a proper subset of a flat section admits interpolation in degree $r-1$.

For fixed $N$ and $d$ along primes tending to infinity, $|S|\le N$ and $p>\max(N,2^d)$ turn every such congruence into equality. The same implication holds for a characteristic-zero limit obtained by the [prime-field quotient construction](../../../TetraStereo/Combinatorics/ZakharovSixField.lean) with exact vanishing ideal. Indeed membership in the affine span of a fixed list, the dimension of the span and the rank of any fixed evaluation matrix are determined by finitely many minors. They agree with their limiting values on a set in the ultrafilter. Polynomials in affine coordinates extend without increasing degree to the ambient space, so ambient evaluation matrices suffice. For a flat larger than the span of $T$, deficiency in degree $r-1$ is already impossible by full interpolation in the smaller dimension. A singleton interpolates by constants.

In particular every failure sequence in dimension six of the fixed size $N=L(6)+1\ge97$ has
$$
                  \dim E_5(S)=N
$$
at all sufficiently large primes and in its characteristic-zero limit. A five-dimensional section can fail quartic interpolation only at size 32, a four-dimensional one can fail cubic interpolation only at size 16, and a three-dimensional one can fail quadratic interpolation only at size 8. These conclusions survive invertible affine coordinate changes. They use the origin of the array as a prime-field limit. An abstract hypothesis of local separation alone does not supply that origin.

## A projection test for fibers of size a power of two

Write a hollow set in coordinates $(x,y)\in\mathbb F_p^h\times\mathbb F_p^r$ with $r\ge1$. Denote the set of heights at a site $x$ by $S_x$. Suppose a nonempty family $B$ of occupied sites has the following properties.

* At each $x\in B$ the space $E_{r-1}(S_x)$ is deficient. Let $h_x$ be a nonzero annihilating weight.
* The linear functionals $P\mapsto\sum_{y\in S_x} h_x(y)P(y)$ on homogeneous polynomials of degree $r$ are proportional over all sites of $B$.

For $p>\max(|S|,2^r)$ every one of these fibers has size $2^r$. That size alone does not serve as the deficiency hypothesis. The following coverage conclusion holds for all primes satisfying the two hypotheses, without a size condition.

**Coverage.** For any list $x_1,\ldots,x_{p-1}$ from $B$, allowing repetitions, and nonzero scalars $c_i$,
$$
                c_1 S_{x_1}+\cdots+c_{p-1} S_{x_{p-1}}=\mathbb F_p^r.
$$
Indeed each fiber is hollow. Its degree-$r$ functional is nonzero by the first theorem. Rescale the weights to make these functionals equal. In the weighted sum of the zero indicator in dimension $r$ with offset $z$ and slots $c_i y_i$, only terms of degree $r$ in every slot contribute. Its value is therefore $\prod_i c_i^r$ times the value obtained using one fixed fiber and all scalars one. That latter value is one, by the calculation of $Z(1,0)$ above. Nonvanishing gives coverage.

In particular $B$ is hollow in the projection. More strongly, no mixed list of $p$ sites with at least $p-1$ entries from $B$ can sum to zero in the projection. Take any height at the last site and complete its negative by coverage. A mixed list of sites gives a mixed list of labels, a contradiction.

There is a useful second condition in place of proportionality when $p>r$. Form
$$
      W_x(U)=\sum_{|\alpha|=r}
        \frac{\sum_{y\in S_x}h_x(y)y^\alpha}{\prod_j\alpha_j!}\,U^\alpha.
$$
If for one monomial order every $W_x$ has leading monomial $U_1\cdots U_r$, the same coverage holds. In fact the only surviving part of the zero indicator has degree $r(p-1)$. By the multinomial theorem the weighted sum equals
$$
 (-1)^r ((p-1)!)^r\left(\prod_i c_i^r\right)
 [U_1^{p-1}\cdots U_r^{p-1}]\prod_i W_{x_i}(U).
$$
The indicated coefficient is the product of the leading coefficients and hence nonzero. Both tests use the same height coordinates at every site.

**An exclusion at 97.** Assume $h+r=6$, $h\ge1$ and $p>\max(|S|,64)$. If $E_{h-1}(B)$ is deficient as well, apply the one-fiber coverage result to $B$ itself, now known to be hollow. Then $(p-1)B=\mathbb F_p^h$. Any occupied site outside $B$ would give a forbidden list by representing its negative. Thus $B$ is the entire projection and
$$
                         |S|=2^h 2^r=64.
$$
For instance in projection dimension two, four sites satisfying either fiber test are impossible at 97 labels, since four evaluations of affine functions in the plane are dependent. In projection dimension three the corresponding exclusion applies to eight such sites with dependent evaluations of quadratics.

For a fixed list of sites in a prime-field limit these hypotheses are detected by finite linear algebra. Each weight is unique up to scale, so one may normalize its value at a chosen label to one. The projection must be represented by the same affine map for the whole array, of full projected rank, and one must keep the coincidence pattern of the sites under reduction. Under these conditions the tests give hollow projected families along the ultrafilter. They impose no restriction on the number of other occupied sites without further geometric information.

## Repeated sums

For a positive integer $k<p$, let $A=kS$ denote the set of sums of $k$ points, with repetitions. The *pure* points are $kx$ for $x\in S$, and all others are *mixed*. A pure point has only its constant representation, since adding $p-k$ copies of $x$ gives a zero sum of length $p$.

Suppose first that $k\mid p-1$. Put $m=(p-1)/k$ and $D_0=dk$. Let $V$ be the annihilator of $E_{D_0-1}(A)$. The restriction map
$$
                 V\longrightarrow \mathbb F_p^S,\qquad
                 \lambda\longmapsto (\lambda(kx))_{x\in S}
$$
has rank at most one. Each nonzero restriction has full support. For $\lambda\in V$ contract $m$ slots with weights $\lambda$ against
$D(a_1+\cdots+a_m+y)$. The degree budget is exactly $mD_0$. As above the result is constant in $y$. At $y=x\in S$ it is $\lambda(kx)^m$, proving the claim by evaluation at one fixed point. Annihilation through degree $D_0$ instead forces zero on every pure point.

By duality, the assignments on pure points that extend by zero on all mixed points to a polynomial of degree at most $D_0-1$ have codimension at most one. In degree $D_0$ every assignment works. The latter conclusion also holds for every fixed $k$ at sufficiently large primes without the congruence assumption. Indeed use $m=\lfloor(p-1)/k\rfloor$ blocks, fill the remaining $b=p-mk$ slots with $x$, and take a weight annihilating through degree $D_0$. The weighted indicator vanishes if
$$
                  m(D_0+1)>d(p-1),
                  \qquad\text{equivalently } m>d(b-1).
$$
This holds eventually since $1\le b\le k$, and its value is $\lambda(kx)^m$ by hollowness.

### A trace in every degree

Return to $k\mid p-1$ and assume the restriction has rank one. Choose $\lambda$ nonzero at a pure point and divide by that value. Now $\lambda(kx)^m=1$ for all $x\in S$. Define
$$
 F(z)=\sum_{a_1,\ldots,a_{m-1}\in A}
     \left(\prod_{i=1}^{m-1}\lambda(a_i)\right)
     D(z+a_1+\cdots+a_{m-1}).
$$
For $m=1$ this means $F=D$. The degree bound is $\deg F\le D_0$. For $a\in A$ and $x\in S$,
$$
 F(a+x)=
 \begin{cases}
    \lambda(kx)^{m-1} & a=kx,\\
    0 & a\ne kx .
 \end{cases}
$$
The same zero-sum argument proves this even if mixed points have several representations.

For a homogeneous polynomial $P$ of degree $t\le D_0$ let
$$
        T(P)(y)=\sum_{a\in A}\lambda(a)P(a)F(a+y).
$$
Its degree is at most $t$ by annihilation in $a$, and $T(P)(x)=P(kx)$ on $S$. The map $T_t$ taking the degree-$t$ part of $T(P)$ is an endomorphism of homogeneous polynomials of degree $t$. Its trace is
$$
                    \operatorname{tr}T_t=\binom{D_0}{t}
                    \qquad\text{in }\mathbb F_p .
$$
In fact only the top homogeneous part $F_{D_0}$ of $F$ contributes. For a monomial $f_\beta z^\beta$ in it, the contribution to the diagonal entry at $P(a)=a^\alpha$, $|\alpha|=t$, is
$f_\beta\binom{\beta}{\alpha}\sum_a\lambda(a)a^\beta$. Summing over $\alpha$ replaces the multinomial product by $\binom{D_0}{t}$ by the binomial theorem. Finally $\sum_a\lambda(a)F_{D_0}(a)=1$ by the normalized $m$-slot calculation.

For $k=1$, $T_t$ induces the identity on $E_t(S)/E_{t-1}(S)$ and vanishes on the kernel of the map from homogeneous polynomials to this quotient. Indeed if $P$ agrees on $S$ with a polynomial of degree less than $t$, replace it by that polynomial in the sum defining $T$ to lower the output degree. Thus
$$
          \dim E_t(S)-\dim E_{t-1}(S)\equiv \binom dt\pmod p
          \qquad(0\le t\le d).
$$
When $p>\max(|S|,2^d)$ these are equalities of integers. They describe every degree in the exceptional case of the first theorem.

### Quadrics forced by a nonzero pure restriction

Assume in addition that $S$ affinely spans $\mathbb F_p^d$, that $d\ge2$ and that $p>k+1$. For $1\le i,j\le d$ define
$$
           B_{ij}(y)=\sum_a\lambda(a)a_i a_j F(a+y)-k^2 y_i y_j .
$$
These polynomials have degree at most two and vanish on $S$. Their homogeneous quadratic parts $B_{ij}^{(2)}$ satisfy
$$
             \sum_i \partial_i B_{ij}^{(2)}(y)=-k(k+1)y_j. \tag{1}
$$
To see this, $T(a_j)(y)=k y_j$ as polynomials since both sides are affine and agree on a spanning set. Its linear term comes entirely from $F_{D_0}$. In differentiating the degree-two output only $F_{D_0}$ contributes as well. Use
$$
 a\cdot\nabla F_{D_0}(a+y)
       =D_0 F_{D_0}(a+y)- y\cdot\nabla F_{D_0}(a+y).
$$
After multiplying by $\lambda(a)a_j$ and summing, the linear part on the right is $(D_0-1)k y_j$. Subtraction of $(d+1)k^2 y_j$ gives (1).

Consequently the leading quadratic parts of polynomials of degree at most two vanishing on $S$ have **trivial common radical**. Indeed a vector $v$ in that radical makes every $\partial_i B_{ij}^{(2)}(v)$ zero, so (1) forces $v=0$. In particular if all vanishing quadrics depend in top degree only on a common proper linear projection, every assignment on the pure points extends by zero on the mixed points in degree $dk-1$. A unique vanishing quadric up to scale must have nonsingular leading form if the restriction has rank one.

The repeated-sum conclusions for a fixed $k$ with a congruence assumption pass to a prime-field limit when the set of primes satisfying that assumption belongs to the ultrafilter. The coincidence pattern of the finitely many $k$-sums, evaluation ranks and the common-radical test are finite linear algebra. For $k=2$ every odd prime satisfies the congruence. No congruence for arbitrary $k$ follows just from the primes tending to infinity.

### A test with two height coordinates

Write $S\subseteq K^{d-2}\times K^2$ in affine coordinates $(x,y)$, over the prime field or a limit field as above. Assume the sites $x$ with three affinely independent heights span the projected space affinely. At each site with four heights $y_i$ spanning their plane, choose a nonzero affine dependence $(u_i)$ and form the symmetric matrix
$$
                         M_x=\sum_i u_i y_i y_i^{\mathsf T}.
$$
Suppose these matrices span the three-dimensional space of symmetric two-by-two matrices. Then the rank-one case of the repeated-sum restriction is impossible under the hypotheses of (1).

Indeed write a vanishing quadric as $y^{\mathsf T} C y+L(x)y+R(x)$ with $C$ symmetric, $L$ affine and $R$ of degree at most two. Pairing at the four heights gives $\operatorname{tr}(C M_x)=0$ at each such site. Since the characteristic is different from two, the trace pairing is nondegenerate, so $C=0$. Evaluating at three affinely independent heights forces $L(x)=0$ at those sites and hence everywhere. All the quadrics therefore factor through the projection, contrary to (1).

These tests constrain the interpolation ranks of possible counterexamples. They do not force a rank deficiency in a configuration with at least 97 labels. In particular full degree-five interpolation alone does not contradict the multiplicity or overlap conditions in the descent.
