# A matching limit for rational interpolation on the factor hyperbola

Research derivation • 14 December 2026

[Note 104](104-residue-trees.md) constructs an auxiliary function using public prime-power information. Here the same quantity that pays for the construction is necessary, to logarithmic accuracy, even if an arbitrary rational function of the two factors is allowed. This identifies an exact obstacle to repairing the sieve of [note 103](103-square-sieve.md) through local divisibility and small real values.

For context see [Chinburg, Hemenway, Heninger and Scherr on capacity bounds for auxiliary polynomials](https://arxiv.org/abs/1605.08065) and [Amini on tree factorials](https://www.math.ens.psl.eu/~amini/Publications/TreeFactorials.pdf). We give a direct argument on $xy=N$ including unbalanced intervals, two local orientations and partial real coverage. No general lower bound on the complexity of factoring is inferred.

## 1. Local hypotheses and result

Use the notation $A,T,X$ of note 104. At a prime $\ell$, allow rational $z\ne0$ with $0\le\nu_\ell(z)\le\nu_\ell(N)$. Thus $z$ and $N/z$ are both locally integral. At a listed prime also require $z$ to meet its specified residue tree. For primes dividing $N$ the proof only needs the extremes $\nu_\ell(z)=0,\nu_\ell(N)$.

Let $F(z)$ be the restriction of a rational function of the two factors to $(z,N/z)$, well-defined as a **nonzero element of $\mathbb Q(z)$**. Require
$$
             \nu_\ell(F(z))\ge0
$$
at every allowed rational argument where the function is defined, separately at every prime. Suppose $|F(z)|<1$ on a measurable part of $[X,2X]$ of length at least $\delta X$, $0<\delta\le1$. The hypotheses force $F$ to be a Laurent polynomial. With $s$ the largest exponent or zero if larger, and $m$ the largest negated exponent or zero if larger, put $n=s+m$. Then $n>0$ and
$$
                   \boxed{T\le A+\log_2 n+\log_2(1/\delta)+O(1).}    \tag{1}
$$

Consequently, for polynomial degree and inverse-polynomial coverage, $T\le A+O(\log b)$ is necessary. Conversely [note 104](104-residue-trees.md) constructs a polynomial of polynomial degree with full coverage at every fixed such slack. When speaking of rational input formulas, the relevant degree is after restriction and cancellation. A short circuit can still have enormous degree.

## 2. Why denominators reduce to powers of the variable

Cancel numerator and denominator over $\mathbb Q$ and clear rational constants. If the denominator has a nonconstant factor $Q$ with $Q(0)\ne0$, some prime outside any prescribed finite set divides a nonzero integer value of $Q$. To see this, let $D$ be a multiple of all the excluded primes and $c=Q(0)$. Then $Q(cDt)/c$ is an integer polynomial in $t$, congruent to one modulo $D$, and can be made larger than one in magnitude. This proves the required instance of Schur's argument.

Exclude the primes in the lists, those dividing $N$, $c$, and the nonzero constant in an integer Bézout relation between numerator and denominator. At a new prime dividing that value, the argument is a unit, the numerator is a unit, and the denominator is divisible by the prime. Avoid the finitely many integer poles when choosing $t$. This contradicts local integrality. Only powers of the variable can remain. A nonzero constant integral everywhere is a nonzero integer and cannot have the claimed small values.

## 3. What the leading coefficients can cost

For a polynomial $P$ of degree at most $n$ integral at every point of a local tree, use the greedy points and monic products of note 104. Expanding successively in $P_t$ for $0\le t\le n$ gives coefficients of valuation at least $-e_t$. Indeed after subtracting the earlier terms the remainder is integral everywhere and vanishes at the earlier points. Evaluate at $a_t$ and divide by $P_t(a_t)$. The resulting multiple of $P_t$ remains integral everywhere by minimality. In particular a degree-$n$ leading coefficient loses at most $e_n\le nR$. This argument works even if the tree is supplied only implicitly as all units.

On unrestricted units the cost is exactly
$$
             e_{\ell,n}=\sum_{j\ge0}
                         \left\lfloor\frac{n}{(\ell-1)\ell^j}\right\rfloor .
$$
Take the increasing positive integers prime to $\ell$. Modulo $\ell^{j+1}$ they traverse all unit classes in repeated identical cycles. At the next point, the number of predecessors in its class is the minimum at every level simultaneously. This proves the formula, including zero cost for $\ell>n+1$.

The sum of these unrestricted costs times $\log_2\ell$ is at most $\log_2(n!)+O(n)$. Compare the first summand with $\lfloor n/\ell\rfloor$. Its excess is at most $1+n/(\ell(\ell-1))$. The remaining sum is at most $n/(\ell-1)^2$. The two weighted reciprocal-square sums converge, and the sum of prime logarithms to $n+1$ is $O(n)$ by the dyadic binomial estimate in note 103.

Write $F(z)=\sum_{i=-m}^s c_i z^i$ and $Y=N/X$. For $s>0$ apply the polynomial estimate to $z^m F(z)$ on the unit orientation at each unlisted prime, and on the supplied tree at each listed one. For $m>0$ apply it to $y^s F(N/y)$ in the other coordinate. At a prime dividing $N$, this uses the other permitted orientation. At listed primes inversion times $N$ preserves all common-prefix lengths since the arguments are units. The tree resistance is therefore identical. The two nonzero leading coefficients, when present, satisfy
$$
       \log_2 |c_s|\ge-nA-\log_2(n!)-O(n),\qquad
       \log_2 |c_{-m}/N^m|\ge-nA-\log_2(n!)-O(n).                  \tag{2}
$$
These are just bounds on the denominators of nonzero rational numbers.

## 4. Real interpolation

In the small-value set choose $n+1$ ordered points separated by at least $\delta X/(2n)$. For example take equally spaced quantiles in measure, approximating endpoints from inside. In Lagrange interpolation on these points the denominator at index $i$ has magnitude at least $(\delta X/(2n))^n i!(n-i)!$. The polynomial $z^m F(z)$ has values bounded by $(2X)^m$. Summing the leading terms of the interpolation formula gives $|c_s|X^s\le(C/\delta)^n$ for an absolute $C$, using $n!\ge(n/e)^n$. Here $e$ in that inequality is Euler's number.

In the $y$ coordinate the image has length at least $\delta Y/4$ since $N/z^2\ge Y/(4X)$. The same proof gives $|c_{-m}/N^m|Y^m\le(C'/\delta)^n$. Combine with (2). The larger of $s\log_2 X$ and $m\log_2 Y$ is at least $nT$, by balancing the two terms with $s+m=n$. If one extreme is absent the other suffices. Division by $n$ proves (1).

## 5. Consequences for the square tests

For $\ell\ge5$ coprime to $N$, every unit $z$ gives the local identities
$$
      a=(N/z-z-2e)/6,\quad y=(z+N/z)/2,\quad
                              N+(3a+e)^2=y^2.
$$
They hold modulo **every power** of $\ell$. Thus retaining both variables and imposing the modular squares does not exclude a single local unit on the parameterized curve. At primes dividing $N$ above 3 the same formulas work for both integral orientations. For $N$ coprime to 6 one may fix an admissible unit class modulo 3 to ensure the indicated branch for $a$. At 2 the two unit factors already have even difference. The cost of this finite adjustment is bounded.

Consequently a locally integral rational function of the candidate and its square root, nonzero on the curve and small on a fixed positive fraction of a balanced interval of factors, would require degree $\Omega(N^{1/4})$ after restriction when these are the only constraints. The polynomial defining the curve itself vanishes identically and gives no second equation. The lower bound allows small functions on isolated points, nonlocal arithmetic constraints and other representations.

Even one-variable interpolation using only the square-test residues in $a$ has little local precision. At $\ell$ the tree for all allowed first digits has $R=\ell/((\ell-1)|S_\ell|)=O(1/\ell)$ from (1) of note 103. Over primes through $b^C$ their total score is $O_C(\log b)$ by the factorial estimate in note 104. This explains the difference between halving a count and supplying enough local agreement for polynomial reconstruction. The next calculation, [note 106](106-index-carries.md), returns to the original binomial through exact lattice indices.
