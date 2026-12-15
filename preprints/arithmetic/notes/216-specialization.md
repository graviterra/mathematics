# A uniform specialization obstruction for multiplicative relations

Research derivation • 15 December 2026

The experiment in [note 213](213-valuation-search.md) looks for an exponent by combining algebraic numbers into a unit. There is a barrier even if the search for combinations is unlimited. For two natural quadratic families and a wide class of polynomial lists of expressions, **almost every input forces every successful cancellation to be a symbolic identity**. That identity yields no positive exponent on the rational side. This holds with repeated or reducible expressions, with arbitrary signed integer weights chosen after seeing all the data, and even when the expressions have degrees growing with the bit length.

This concerns a particular type of relation search. It gives no general computational lower bound for the averages or for factoring. For related topics see [Ostafe, Sha, Shparlinski and Zannier on multiplicative dependence under specialization](https://arxiv.org/abs/1706.05874) and [Dartyge, Martin and Tenenbaum on smooth polynomial values](https://personal.math.ubc.ca/~gerg/papers/downloads/PVFLPF.pdf). The argument here needs uniformity for lists, exceptional primes and coefficients that can all change from one input interval to the next. We give the details and make no priority claim.

## 1. A large prime outside any prescribed short list

Let $X$ tend to infinity, $b=\log X$ in this note, and $I\subset[X,2X)$ be any interval containing $L\ge X^\delta$ integers, for fixed $0<\delta<1$. Fix $0<\epsilon<1/2$. On that interval take at most $b^C$ primitive nonconstant integer polynomials $P$ of degrees at most $b^{1/2-\epsilon}$. Fix also a list of at most $b^C$ forbidden primes. The data are fixed on $I$, with no required agreement between different intervals.

**Lemma.** For any fixed $K>0$ and any fixed $A_0>0$, except at $O(L b^{-K})$ integers $n\in I$, each $P(n)$ is nonzero and has a prime divisor above $b^{A_0}$ outside the forbidden list. The constant is uniform even in coefficient heights. The size of the forbidden list is charged separately.

**Root count.** For a single polynomial of degree $d$, let $\rho(q)$ count roots modulo $q$. For every prime $p$ and $k\ge1$,
$$
                     \rho(p^k)/p^k\le d\,p^{-\lceil k/d\rceil}.             \tag{1}
$$
Otherwise choose $d+1$ roots in distinct classes modulo $p^{\lceil k/d\rceil}$. In each Lagrange basis term the denominator has $p$-valuation at most $d(\lceil k/d\rceil-1)<k$, whereas the value being interpolated is divisible by $p^k$. Consequently every coefficient of $P$ would be divisible by $p$. Primitivity excludes this. This argument needs no assumption on the discriminant. The root count is multiplicative by CRT.

Choose a fixed $A\ge\max(2,A_0)$ sufficiently large in terms of $C,K$, and put $y=b^A$. For each forbidden prime above $y$ the fraction of $n$ with $p\mid P(n)$ is at most $d(1/y+1/L)$ by counting roots and complete residue classes. A union bound over polynomials and forbidden primes costs $O(b^{-K})$ after increasing $A$. We need only rule out $y$-smooth values, where smooth means every prime divisor is at most $y$.

**A weighted divisor estimate.** Put $V=X^{\delta/4}$. The bound $|P(n)|<V$ puts $n$ within $V^{1/d}$ of one of the $d$ complex roots since the leading coefficient has absolute value at least one. This accounts for at most $d(2V+1)$ integers, negligible here. Each remaining smooth value contains a divisor $u$ in $[V,Vy]$, by multiplying prime factors until the product first reaches $V$. Put
$$
        \eta=\epsilon/(2Ad),\qquad
        J_\eta(p^k)=p^{k\eta}-p^{(k-1)\eta}
$$
and extend multiplicatively with $J_\eta(1)=1$. All terms are nonnegative. The sum over divisors of $u$ is $u^\eta$. Thus a large smooth value contributes at least $V^\eta$ to the sum of $J_\eta(m)$ over its smooth divisors $m\le Vy$. Since $Vy<L$ for large $X$, averaging the latter sum over the interval bounds the fraction of large smooth values by
$$
        2V^{-\eta}\prod_{p\le y}
          \left(1+\sum_{k\ge1}J_\eta(p^k)\rho(p^k)/p^k\right).            \tag{2}
$$
To see the factor two, each class modulo $m\le L$ occurs at most $2L/m$ times. Including even the exceptional small values when bounding the truncated sum is harmless.

Group exponents in blocks $(j-1)d< k\le jd$. The weights telescope within a block. By (1) the inner sum is at most
$$
               d\sum_{j\ge1}p^{-j}(p^{jd\eta}-p^{(j-1)d\eta})
                  =d\,\frac{p^{d\eta}-1}{p-p^{d\eta}}.
$$
The log of the product in (2) is therefore $O(d\, b^{\epsilon/2}\log b)$, using $y^{d\eta}=b^{\epsilon/2}$ and the harmonic sum through $y$. In contrast $\eta\log V=\epsilon\delta b/(8Ad)$. The ratio of the error bound to this last quantity is $O(b^{-3\epsilon/2}\log b)$, which tends to zero. The smooth fraction decays faster than any inverse power of $b$. Summing over the list and including the two earlier exceptions proves the lemma. The telescoping weights matter when the degree grows.

## 2. The formal factorization survives substitution

Suppose the polynomials are also pairwise coprime over $\mathbb Q$ and their coefficient bit lengths are polynomial in $b$. Add to the forbidden list the prime factors of every nonzero pairwise resultant and of the nonzero rational constants in use, including denominators. This costs only polynomially many primes. Indeed each resultant is a polynomial-size determinant with entries of polynomial bit length. No algorithm has to factor these resultants for this proof.

At a nonexceptional input, the large prime for each $P$ can divide no other $P'(n)$ on the list. In particular if a signed product
$$
                        \prod_j P_j(n)^{z_j}
$$
has prime support confined to the forbidden list and the primes up to $b^{A_0}$, every $z_j$ is zero. This holds simultaneously for all integer vectors, without an exponent bound. For a list of rational functions, first separate the distinct primitive irreducible factors of all numerators and denominators. The conclusion is that all nonconstant factors cancel **as functions**. Contents may remain. The degree and bit constraints on the separated list follow, for instance, by bounding the roots of each input polynomial by one plus its largest absolute coefficient, and then using the elementary symmetric functions and Gauss's lemma.

## 3. Two families in which even the surviving identities cannot help

On the same interval choose a polynomial number of pairs of marks $g_i(T,Z)\in\mathbb Z[T,Z]$ and $u_i(T)\in\mathbb Z[T]$. Their coefficient bit lengths are polynomial in $b$ and their total degrees are at most $b^{1/2-\epsilon}/2$. We describe a condition under which there is **no** vector $z$ with
$$
 \prod_i g_i(n,\theta)^{z_i}\text{ an algebraic unit},
 \qquad
 \left|\prod_i u_i(n)^{z_i}\right|=t^E,\qquad E>0,\quad 2\le t\le b^{A_0}.        \tag{3}
$$
The assertion concerns almost all $n$ in the lemma's precise sense. Zero marks cannot be used. In the compatible pairs below the rational and algebraic values have the same image modulo $n$ when the algebraic variable maps to the indicated evaluation point. The rational identity $u_i(0)=g_i(0,m)$ is required at the integer level, with $m$ specified below.

### Imaginary quadratic ring

Fix an integer $m$ on the interval, of polynomial bit length, with $n>m^2$. Use $\theta^2=m^2-n$ and $u_i(0)=g_i(0,m)$. The integer $m$ can be $\lfloor\sqrt n\rfloor$ by dividing the input range into intervals of constancy. Put
$$
                  G_i(Z)=g_i(m^2-Z^2,Z).
$$
Factor the $G_i$ into contents and distinct primitive irreducibles $h(Z)$. For each such $h$, the norm $h(\theta)h(-\theta)$ is a nonconstant integer polynomial in $n$ of degree $\deg h$, by its leading term. Remove its content when applying the lemma.

### Real quadratic ring

Use $\theta^2-n\theta-1=0$, set $m=1$ for compatibility, and put
$$
                  G_i(Z)=g_i(Z-Z^{-1},Z).
$$
These are Laurent polynomials. Separate contents and powers of $Z$ in addition to the distinct primitive irreducibles $h$ with $h(0)\ne0$. Their norms $h(\theta)h(-1/\theta)$ are integer polynomials in $n$ by symmetry. For degree $a$ and leading coefficient $c$ the leading term is $c h(0)n^a$, as seen by taking the root $\theta$ asymptotic to $n$. Again the degree is exactly $\deg h$. Powers of $\theta$ are units.

### Why norm collisions between conjugates do not invalidate the conclusion

In either case the degrees of the norm polynomials are bounded by twice the original total degree. Their heights have polynomial bit length by substitution and the elementary root bound. Apply section 1 to these norm polynomials, forbidding content primes and prime factors of pairwise resultants of the **distinct $h$ in the variable $Z$**. There is no demand that the norm polynomials be relatively prime. Indeed two conjugate factors can have identical norms.

For each $h$ there is now a large prime $p$ dividing its specialized norm, and a prime ideal over $p$ in the field's ring of integers dividing $h(\theta)$. This follows also by taking the determinant of multiplication modulo $p$ and a maximal ideal containing the nonunit. That ideal contains no other $h'(\theta)$, as otherwise the integer resultant of $h,h'$ would belong to it. It contains no content or denominator in use. Thus the unit equation in (3) forces the total exponent of this particular $h$ to vanish. This is true for every $h$. The only possible product as a function of $Z$ is a rational constant in the imaginary case, or a rational constant times $Z^j$ in the real case. The constant must be $\pm1$ because it is itself an algebraic unit.

Apply section 2 independently to the rational marks. Their product in (3) is supported on small primes, so it too must be constant as a rational function of $T$. For marks with $g_i(0,m)\ne0$, evaluate at $T=0$ and $Z=m$. Compatibility and the preceding paragraph give absolute value one, contradicting (3). **The nonvanishing assumption $g_i(0,m)\ne0$ is part of this conclusion.** A mark vanishing there has $u_i(n)$ divisible by $n$ and is already unsuitable for unit-valued modular evaluation.

These arguments prove the obstruction for arbitrarily chosen integer combinations of the list. On intervals with $m=\lfloor\sqrt n\rfloor$ the complete cells have length comparable to $\sqrt X$. At most two boundary cells can be discarded at a total cost $O(\sqrt X)$. Hence the result holds in the whole dyadic range. In particular it covers any box of linear marks of side polynomial in $\log n$ in note 213. It also covers an adaptive subset of a common bounded list. It does not cover choosing an unrelated list on every individual input.

## 4. Extension to a rational function parameter

There is a more precise support rule. On one cell let $P(Z)$ be monic of degree $a$, $Q(Z)$ nonzero of smaller degree, and $\gcd(P,Q)=1$ in $\mathbb Q[Z]$. Suppose $P(m)=0$ at an integer $m$ and use a root $\theta$ of $P(Z)-nQ(Z)$. Restrict the conclusion to inputs where this polynomial is irreducible. Assume polynomial bit heights, polynomial list sizes and degrees, and $a$ times the maximum total degree of the marks bounded by $b^{1/2-\epsilon}$. The same compatibility and nonvanishing conditions hold at $m$.

**Support rule.** Outside the same size exceptional set, if the algebraic product is a unit and the rational product is supported on primes through $b^{A_0}$, then the rational product is supported on primes dividing $\operatorname{Res}(P,Q)$. In particular, if this resultant is a unit, the rational product must be $\pm1$.

To prove it, substitute $T=P(Z)/Q(Z)$ in each algebraic mark. Clear powers of $Q$ and separate contents. For every distinct irreducible factor $h$ not dividing $Q$, the norm polynomial
$$
                       \operatorname{Res}_Z(P-TQ,h)
$$
has degree exactly $\deg h$ in $T$. Evaluate the resultant at the roots of $h$ to see that its top coefficient is nonzero. The bound on pulled-back degrees applies. Forbid primes of fixed contents and pairwise resultants, including resultants with factors of $Q$. The argument of section 3 kills every factor except the distinct primitive irreducibles $q_j$ of $Q$. Write the resulting function as $c\prod_j q_j(Z)^{v_j}$ with rational $c\ne0$. The unit norm now gives
$$
                    |c|^a\prod_j|\operatorname{Res}(P,q_j)|^{v_j}=1.
$$
Every prime of $c$ must divide $\operatorname{Res}(P,Q)$. Every prime of $q_j(m)$ divides it too, since $Z-m$ divides $P$. The rational product cancels symbolically by section 2 and can be evaluated at zero. Its value is $c\prod_j q_j(m)^{v_j}$, as claimed.

The two earlier examples have $(P,Q)=(Z^2-1,Z)$ and $(Z^2-m^2,-1)$, respectively. Their resultants have absolute value one. The general rule also identifies precisely where a surviving rational prime would have to be sought in this family. Placing it in the resultant does not prove an extractable relation.

## 5. A finite diagnostic

For primitive linear marks $a\theta+k$, $1\le a\le B$, $0<|k|\le B$, a rational prime above $2B^2$ dividing the norm supplies a private prime ideal among these marks. A common prime ideal would force divisibility of the nonzero determinant $ak'-a'k$ of absolute value at most $2B^2$. This simple sufficient obstruction has no smoothness heuristic. The real and imaginary norm formulas are in note 213.

[The diagnostic](private-marks.csv) used $B$ equal to the binary bit length, independently of the searches of note 213. Across 22 inputs each family had 145,844 primitive marks. Only 34 real and 3,560 imaginary marks survived this test. At the 120-bit input neither family retained a mark, while the 127-bit input retained eight imaginary marks. The test rules out using the discarded columns in (3). A surviving column need not yield a relation.

## 6. Design consequence

For these families, increasing the number of tested powers or changing the elimination order cannot cure the obstruction. A new construction needs to change the source of the relations. Examples outside the theorem include an input-dependent family that varies rapidly even within each interval, a different specialization with useful nonconstant units at the evaluation point, and much larger degrees or lists. Being outside this result carries no success guarantee. For a distinct argument about parity of square products, where a private prime needs **odd** valuation, see [note 215](215-private-primes.md).
