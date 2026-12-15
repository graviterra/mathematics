# Why fresh random classes with a fixed number of probes cannot suffice

Research derivation • 15 December 2026

[The capacity bound](247-span-capacity.md) rules out a long sequence of diffuse single values. But a reduced form gives several tightly dependent values, such as its two outer coefficients and a diagonal. Here is a separate result that allows such dependence **within a form**, and adaptive selection of the forms and probes under a conditional probability bound.

## Statement

Let $Y=\sqrt N$ tend to infinity. At each of at most a fixed polynomial in $\log Y$ rounds, choose an odd **squarefree** $M\equiv3\bmod4$ with $Y^2\le M\le Y^2(\log Y)^A$ for a fixed $A$. It can depend on the history. Given this choice and the history, draw a reduced primitive form $F$ of discriminant $-M$, with probability of each form at most $Y^{-1+o(1)}$ uniformly. Choose up to a fixed number $d\ge1$ of primitive integral pairs, distinct up to sign, with entries bounded by a fixed polynomial in $\log Y$. The pairs can be chosen after seeing the form. Output their positive form values.

**Theorem.** With probability at least $1-Y^{-\lambda+o(1)}$ there is no nonempty subset of the emitted values whose product is a square. Take $C\ge2$ large enough that the total number of distinct primes in all earlier values at any step is at most $(\log Y)^C$. This is possible because the number of values is polylogarithmic and their bit lengths are $O(\log Y)$. One permissible choice is
$$
       \delta=1/C,\qquad \lambda=\delta/(2d+2).
$$
This is an asymptotic result. It excludes the strategy of repeatedly replacing an unsuccessful table by unrelated diffuse draws with a bounded number of evaluations per draw. **It does not apply to a deterministic walk through many powers of one class given its prior states.** In particular it gives no success or failure guarantee for [the measured tables](246-fresh.md).

## 1. A single value has few forms

For a fixed primitive pair $u$, the integral change of variables with first column $u$ and determinant one transforms a representation $F(u)=q$ to a form with leading coefficient $q$. Its middle coefficient is a solution of $b^2\equiv-M\bmod4q$, taken modulo $2q$. Each such choice determines at most one reduced representative by reduction and uniqueness. Since $M$ is odd squarefree there are at most $4\cdot 2^{\omega(q)}$ roots modulo $4q$. At an odd prime of $M$ a solution is impossible above exponent one, and at other odd primes a unit root lifts uniquely. Here and below the divisor bound $\tau(n)=n^{o(1)}$ is uniform for $n$ of size polynomial in $Y$, in the sense of an upper bound $Y^{o(1)}$. For example for any $\epsilon>0$ one has $j+1\le p^{\epsilon j}$ except for finitely many primes, and at those primes the ratio is bounded.

It follows that at most $Y^{1-\lambda+o(1)}$ forms have leading coefficient $a<Y^{1-\lambda}$. For the rest the reduced inequalities $|b|\le a\le c$, $a\le\sqrt{M/3}$ and $4ac=b^2+M$ bound every allowed evaluation by
$$
     Z=Y^{1+\lambda+o(1)} .
$$
All choices of pairs together cost only a factor $Y^{o(1)}$ in counting.

## 2. Two values rarely share a large divisor

Fix two allowed pairs $u,v$. Their determinant $\Delta$ is nonzero by primitivity and distinctness up to sign. Write $A_1=F(u)$, $A_2=F(v)$ and $B=F(u+v)-A_1-A_2$. Put $D=M\Delta^2$. Then
$$
          B^2+D=4A_1A_2,\qquad |B|\le 2Z.
$$
For a fixed $B$ there are at most $Y^{o(1)}$ forms, by the divisor bound on $4A_1A_2$ and inversion of the fixed two-vector change of basis over the rationals.

Let $g=\gcd(A_1,A_2)$ and $G=Y^{2\lambda}$. We show that the number of forms with $g\ge G$ is at most
$$
              (Z/G+Z^{2/3})Y^{o(1)}.                          \tag{1}
$$
For $G\le g\le Z^{2/3}$ count roots of $B^2\equiv-D\bmod g^2$. The number of roots is at most $4\cdot2^{\omega(g)}|\Delta|$. Indeed at each prime a zero right side contributes at most the square divisors in $D$, while a nonzero right side has even valuation $2v$ if solvable and contributes at most two unit choices times $p^v$ at an odd prime, four at two. The largest square divisor of $D$ is $\Delta^2$. Summing $O(Z/g^2+1)Y^{o(1)}$ gives (1) for this range.

For $g>Z^{2/3}$ put $t=(B^2+D)/g^2\le4Z^{2/3}$. For each fixed $t$ put $h=\gcd(B,g)$, so $h^2\mid D$ and $h\mid\Delta$. With $z=|B|/h$, $l=g/h$ and $R=D/h^2$ we have
$$
           z^2-tl^2=-R,\quad \gcd(z,l)=1,\quad \gcd(l,R)=1 .
$$
Thus $r=z/l\bmod R$ solves $r^2=t\bmod R$. At most $4\cdot2^{\omega(R)}|\Delta|$ residues are possible. This time use that the number of roots of any quadratic square congruence modulo $p^j$ is bounded by the unit-root factor times $p^{\lfloor j/2\rfloor}$, and the square part of $R$ divides $\Delta^2$.

For a common $t,h,r$, take two pairs and put $U_i=z_i+l_i\sqrt t>0$. The quotient is
$$
 \frac{U_1}{U_2}=
 \frac{t l_1l_2-z_1z_2}{R}
 +\frac{z_1l_2-l_1z_2}{R}\sqrt t .
$$
Both coefficients are integers by the common residue. The formal norm is one. If the ratio is greater than one, its average with its reciprocal is an integer at least two. Therefore distinct values are spaced by a factor at least $2+\sqrt3$. This argument also works if $t$ is a square by using the displayed norm identity. Each $U_i$ determines its pair since $z_i-l_i\sqrt t=-R/U_i$. They lie between one and $4Z$, giving $O(\log Z)$ choices, up to the sign of $B$. Summing over $t$ and the $Y^{o(1)}$ possibilities at each $t$ proves (1).

The bound in (1) is at most $Y^{1-\lambda+o(1)}$ since $\lambda\le1/5$. A union bound covers all allowed pairs. This estimate is needed because values from the same form cannot be treated as independent.

## 3. The latest form in a dependence

Condition on the history. Let $P$ contain all primes occurring in the earlier positive integers. Suppose a square dependence uses some values of the new form. Take one selected value $q$. Every prime outside $P$ with odd valuation in $q$ must divide another selected value of the same form. Outside (1), the product $w$ of these distinct primes divides a product of at most $d-1$ pairwise gcds and satisfies $w\le G^{d-1}$. Then $q/w$ has square class supported on $P$.

By [note 247](247-span-capacity.md) the number of possible $q$ is at most
$$
 G^{d-1} B_{\lfloor(\log Y)^C\rfloor}(Z)
 \le Y^{2\lambda(d-1)+(1+\lambda)(1-\delta)+o(1)}
 \le Y^{1-\lambda+o(1)} .
$$
This allows all small outside products $w$, even those that could never occur. Section 1 converts the count to the same bound on the number of forms. Including the exceptions of sections 1 and 2, multiplying by the point probability and summing over rounds proves the theorem.

## 4. What is a diffuse class source?

A uniform random class meets the hypothesis for these discriminants. The number of proper classes is at least $Y^{1-o(1)}$ by [Siegel's class-number bound for negative fundamental discriminants](https://link.springer.com/article/10.1186/s40687-017-0109-x). The asymptotic constant is ineffective. Squaring such a class still meets the hypothesis. Each nonempty fiber has size the number of self-inverse classes. The two boundary factorizations of [note 229](229-reduced-powers.md), including the principal case, give at most $2\tau(M)=Y^{o(1)}$ such classes. The same reasoning works after any fixed number of squarings. The point-probability hypothesis itself is enough for the theorem and needs no class-number estimate.

For a finite check of the counting identities, [the form audit](form-gcd-check.csv) enumerated 17,784 reduced forms at 831 odd squarefree discriminant magnitudes through 4,095, excluding three. Counts agreed with PARI class numbers. The 266,760 pairs of evaluations included 50,352 with $h>1$ and 167 comparisons with an earlier distinct solution in the same quotient class. Each gave integral coefficients and the claimed norm-one identity. These tests check arithmetic identities. They do not estimate an asymptotic failure probability for the actual exponent walks.
