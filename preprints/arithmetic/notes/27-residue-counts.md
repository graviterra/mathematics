# Recovering the primes from small residue counts on the original integer

## What changed

Let $N>1$ be odd with bit length $b$. The following counts are sufficient for deterministic polynomial-time factorization. Take primes $q,\ell$ of size polynomial in $b$ with $q=r\ell+1$ and $q\nmid N$. For $c$ in the order-$\ell$ subgroup of $\mathbb F_q^\times$, supply

$$
        H_q(c)=\#\{d>0:d\mid N,\quad d^r\equiv c\bmod q\}\bmod\ell.
        \tag{1}
$$

**Theorem.** There is an algorithm that first selects one $r$ and a polynomial-size list of such pairs $(q,\ell)$ from $N$ alone. Given their counts (1) it deterministically recovers every prime and exponent in polynomial time in $b$. The list is independent of the answers. Ordinary counts of divisors by residue modulo $q$, reduced modulo $\ell$, also suffice by adding the appropriate entries.

All the counts concern the same integer $N$ and include both small and large divisors. Each count uses $O(\log b)$ bits. Neither its definition nor the decoder requires the order of the divisors by size. This removes the large residue moduli, lower-half restriction and adaptive refinement in [note 21](21-ordinary-products.md), at the cost of changing the characteristic of the counts. In contrast to [note 24](24-divisor-moments.md), no individual count needs linear precision. The total number of bits can be much larger.

The proof has two separate parts. In each small field a logarithm separates the contributions of the primes. Then **a single integer polynomial** combines the answers across fields. Its coefficients can be reconstructed without ever assigning a residue at one prime modulus to a particular residue at another.

No polynomial-time algorithm for evaluating (1) from $N$ is established here. That step is the unresolved part of this approach to the [binomial decision](01-signatures.md). Section 7 proves a polynomial-time converse from a supplied factorization. This makes the cost of the counts explicit.

## 1. Parameters and labels

Let $w$ be the greatest integer such that $\prod_{j=1}^{w}(2j+1)\le N$. The number $t$ of distinct prime factors of $N$ is at most $w$ by ordering them. Write $N=\prod_{i=1}^t p_i^{e_i}$ and $s_i=e_i+1$ for the proof. We have $s_i\le b+1$.

Require
$$
       \ell>\max(4w+1,b+1),\qquad
             B_{2j}\ne0\bmod\ell\quad(1\le j\le2w),       \tag{2}
$$
where $B_j$ are the Bernoulli numbers with $B_1=-1/2$. All the denominators here are units by the elementary recurrence in [note 24](24-divisor-moments.md). The choice of enough moduli is proved below.

Choose $g\ne1$ among $r$th powers in the multiplicative group modulo $q$. There is such a value since $X^r-1$ has at most $r<q-1$ roots. Then $g^\ell=1$ and $g$ has order exactly $\ell$. Define $a(d)\in\mathbb F_\ell$ for $q\nmid d$ by
$$
                      g^{a(d)}=d^r\bmod q.
$$
All these logarithms can be tabulated by listing $\ell$ powers of $g$. This is an enumeration of a group of polynomial size, regardless of the size of $N$. We have $a(xy)=a(x)+a(y)$. Put $a_i=a(p_i)$.

## 2. Recovering the endpoints in characteristic $\ell$

From (1) obtain $\tau=\sum_c H_q(c)\bmod\ell$. This is the residue of the divisor count $\prod_i s_i$, nonzero by (2). Form the truncated series over $\mathbb F_\ell$
$$
 C(X)=\frac1\tau\sum_{a=0}^{\ell-1}H_q(g^a)\exp(aX)
                 \pmod{X^{4w+1}}.
$$
Only the first $4w+1$ coefficients are used. Every required factorial and integer division is invertible. The formal exponential multiplication identity through this degree gives
$$
           C(X)=\prod_{i=1}^t
             \frac{1+\exp(a_i X)+\cdots+\exp(e_i a_i X)}{s_i}.
$$
For one variable $z$, put $\phi(z)=\log((\exp(z)-1)/z)$. Its linear term is $z/2$, and its positive even terms are $B_m z^m/(m\,m!)$ with no higher odd terms. Differentiate the formal logarithm to verify these identities. The normalized geometric factor has logarithm $\phi(s_i z)-\phi(z)$. This is an identity of series first proved over the rationals and then reduced through the required degree. The coefficient in degree $4w$ may involve $(4w+1)!$, which is covered by (2). Even the case $a_i=0$ is valid by substitution in the series.

Consequently the following $2w$ field values are known:
$$
 P_j=\frac{(2j)(2j)!}{B_{2j}}[X^{2j}]\log C(X)
       =\sum_{i=1}^t \left((s_i a_i)^{2j}-a_i^{2j}\right).
       \tag{3}
$$
In particular, the intermediate exponents do not occur. Ordinary polynomial operations now compute
$$
 \exp\left(-\sum_{j=1}^{2w} P_j T^j/j\right)
     \equiv \prod_i\frac{1-(s_i a_i)^2T}{1-a_i^2 T}
          \pmod {T^{2w+1}} .                                  \tag{4}
$$

The series on the left determines the reduced fraction on the right. Solve for polynomials of degrees at most $w$, denominator constant 1, by equating coefficients through degree $2w$. Cross multiplication of any two solutions gives a polynomial of degree at most $2w$ vanishing to order $2w+1$. Hence the fractions agree. Reduce by their polynomial gcd. Equivalently minimize the denominator degree first. A nonconstant common factor would violate that minimum.

## 3. What can go wrong in one field?

Call the degree of the reduced denominator $d_q$. Always $d_q\le t$. There are exactly two ways to lose degree.

1. A zero label $a_i=0$ removes its factor.
2. A nonzero squared denominator label equals a squared numerator label, so $a_i=\pm s_j a_j$ for some $j$.

Repeated labels **on the same side** cause no loss by themselves. With $d_q=t$ the full multiset of denominator labels squared is known, including multiplicities. Reverse the denominator and trial-divide by linear polynomials over $\mathbb F_\ell$. For each root $a_i^2$ either square root $u$ yields the same value
$$
                g^u+g^{-u}\equiv p_i^r+p_i^{-r}\pmod q.        \tag{5}
$$
No sign disambiguation is required. This calculation uses both fields. The polynomial in (4) is over $\mathbb F_\ell$ and (5) is in $\mathbb F_q$.

## 4. One polynomial for all the retained moduli

Use the same $r$ throughout. Consider
$$
 \boxed{\displaystyle
            F_r(Z)=N^r\prod_{i=1}^t (Z-p_i^r-p_i^{-r}) .}      \tag{6}
$$
Its coefficients are integers because $\prod_i p_i^r$ divides $N^r$. When $d_q=t$, (5) gives **every coefficient of (6) modulo $q$**. The product is symmetric, making the unknown correspondence between moduli irrelevant.

The sum of absolute coefficient values is at most
$$
 N^r \prod_i (1+p_i^r+p_i^{-r})
 \ \le\ 2^w N^{2r}
 \ <\ 2^{2br+2w}.
$$
The bound uses $1+x+x^{-1}\le2x$ for $x\ge2$. Thus a product of distinct retained moduli exceeding $2^{2br+2w+1}$ gives the coefficients exactly by signed Chinese remaindering.

All roots of (6) are positive, real, distinct and nonintegral. The integer part of each is precisely $p_i^r$. For an integer $z$ count the roots above $z$ by sign variations in $F_r(Z+z)$, ignoring zero coefficients. Descartes' rule is exact here because the bounds for positive and negative roots add to at most the degree and every root is real and nonzero after the shift. Bisect between $1$ and $N^r+1$, following only occupied intervals. At a unit interval take the exact $r$th root of its lower endpoint. Divide $N$ repeatedly by the recovered primes to obtain their multiplicities. There are at most $w$ occupied intervals at each depth and $O(br)$ levels. All translated coefficients have polynomial bit length.

The remaining issues are how to know which degrees are complete and whether a sufficiently large batch at a *common* $r$ exists.

## 5. A bound on lost moduli that uses no hidden inputs

For a fixed $r$ consider the positive integer
$$
 E_r=N\prod_i(p_i^r-1)
 \prod_{i\ne j} |p_i^r-p_j^{r s_j}|(p_i^r p_j^{r s_j}-1).
$$
The last product uses ordered pairs. All its factors are nonzero by unique factorization. This integer is used only for the proof.

Every prime $q$ we skip because it divides $N$, and every $q$ with $d_q<t$ among those satisfying (2), divides $E_r$. A zero label gives $p_i^r=1\bmod q$. For a nonzero label a cancellation with the same index would give $s_i=\pm1\bmod\ell$. This is impossible since $2\le s_i\le b$ (indeed $2^{e_i}\le N<2^b$) and $\ell>b+1$. A cancellation with a different index gives one of the last two congruences by exponentiation with base $g$.

Use $\sum_i\log_2 p_i\le b$ and $\sum_i s_i\log_2 p_i\le2b$. For each ordered pair, bound each of its two factors by $p_i^r p_j^{r s_j}$. This gives
$$
   \log_2 E_r < b+br+6(t-1)br \le (6w+1)br.
$$
Accordingly the following test is sufficient **before any divisor counts are requested**:
$$
   \boxed{\displaystyle
   \prod_{\text{selected }q} q > 2^{(6w+3)br+2w+1} .}          \tag{7}
$$
Remove $q\mid N$, decode (4) at all other selected fields and keep exactly those of maximum observed denominator degree. Indeed after removing every possible loss the remaining product still exceeds $2^{2br+2w+1}$. At least one complete field exists. The maximum must therefore be $t$, and all the retained fields give the same integer polynomial modulo their respective primes. This proves correctness of the selection rule without precomputing $t$.

## 6. Finding the batch in polynomial time

Double $X$ from 8. Put $Y=\lfloor X^{1/3}\rfloor$. For each prime $q\le X$ consider the prime divisor $\ell$ of $q-1$ with $\ell^2>q$, if one exists. It is unique. Keep $q$ when (2) holds and $r=(q-1)/\ell\le Y$. Group them by $r$. Use the first group satisfying (7), checking products by integer arithmetic. This test can include primes dividing $N$ because the loss budget included them.

We use the [Baker–Harman result as stated in Kurlberg and Pomerance, Lemma 19](https://math.dartmouth.edu/~carlp/PDF/par11.pdf#page=13). A positive proportion of primes $q$ have a prime factor $\ell>q^{0.677}$ of $q-1$. Among $q\le X$ discard those below $\sqrt X$. The remaining such primes have product with base-two logarithm $\gg X$, by the elementary order of magnitude of the prime counting function. They have $\ell^2>q$, $r<X^{0.323}$ and $\ell>X^{0.677/2}$.

Here is an explicit cost bound for the Bernoulli exclusions. For $m\ge1$, $(m+1)!B_m$ is an integer by induction in the recurrence
$$
           (m+1)B_m=-\sum_{j=0}^{m-1}\binom{m+1}{j}B_j .
$$
Furthermore $|B_m|\le m!$. After the inductive bound on the right, division by $m!$ and $m+1$ leaves at most $\sum_{h=2}^{m+1}1/h!<1$. The even numbers in question are nonzero by the parity proof for $2B_m$ in note 24. The product of their nonzero integer numerators thus has bit length $O(w^2\log(2w))$. At most this many different primes $\ell$ divide that product. For any such $\ell$, at most $Y$ primes $q=r\ell+1$ can have $r\le Y$. Their total possible loss in the logarithm of the product is
$$
                    O\big(Yw^2\log(2w)\log X\big).
$$

For $X$ between $b^7$ and $2b^7$ and sufficiently large $b$, the lower bound on $\ell$ covers the size constraint in (2), and this last loss is $o(X)$. If no group passed (7), the sum of the logarithms of all group products would be at most
$$
 \sum_{r=1}^{Y}\big((6w+3)br+2w+1\big)=O(b^2 X^{2/3})=o(X).
$$
This contradicts the surviving lower bound. For any fixed small $b$ the same comparison as $X$ tends to infinity gives termination. Hence the stopping value is $O(b^7)$, without requiring an explicit asymptotic constant in the algorithm. Trial division of the auxiliary integers, finite field tables, rational reconstruction in (4), integer products and root searches have polynomial bit cost. No assumption that there are infinitely many primes of the form $2\ell+1$ is needed.

## 7. Converse and a smaller set of requested counts

Given a factorization, compute (1) by cyclic convolution of the vectors $\sum_{k=0}^{e_i}[ka_i]$ on the additive group of $\mathbb F_\ell$. Here $[x]$ denotes a unit mass, with multiplication $[x][y]=[x+y]$. Reducing coefficients modulo $\ell$ after each product is exact. The vector length and all exponents are polynomial in $b$ for this family. The two problems therefore have deterministic polynomial-time reductions in both directions. This equivalence is for factorization and the count family. The reverse reduction from the original pair predicate in [note 02](02-linear-reduction.md) was proved for semiprimes.

There is no need to supply the histogram itself. The only observations used in section 2 are the normalized moments
$$
             \frac{1}{\tau}\sum_{d\mid N}a(d)^j\bmod\ell,
                      \qquad 1\le j\le4w.
$$
In fact the mean is $a(N)/2$ by pairing $d$ with $N/d$. The variable $a(d)-a(N)/2$ has all odd moments zero by the same involution, including the possible fixed divisor. Thus just the $2w$ **even centered moments** suffice. Multiply their exponential generating series by $\exp(a(N)X/2)$ to obtain $C(X)$. This version needs no separate $\tau$ input when the normalized moments are given.

The first moment can always be evaluated directly from $N$. For semiprimes the first unknown centered moment alone suffices, as [note 28](28-disagreement.md) shows.

## 8. Example and stress tests

For $45=3^2\cdot5$, $q=47$, $r=2$, $\ell=23$ and $g=4$, the six occupied labels are $0,1,5,9,15,19$, each with count one. Formula (3) gives $3,8,12,2$. The reduced fraction in (4) is
$$
                     \frac{1+15T+12T^2}{1+18T+8T^2}\pmod{23}.
$$
The squared labels are $4^2,9^2\bmod23$. Formula (5) and multiplication by $45^2$ give $25+28Z+4Z^2\bmod47$. The full batch recovers
$$
          F_2(Z)=461988-69156Z+2025 Z^2.
$$
Its roots have integer parts 9 and 25. Taking square roots and checking multiplicities yields 3 twice and 5 once.

* [Main census](residue-counts.csv). All 269 factorizations were recovered with the sufficient batch rule. Among 14,129 projections, 9 lost degree from a zero label and 157 from a cross cancellation. The 13,963 retained projections included 29 with repeated squared labels. All 9,471 small binomial decisions matched explicit computation.
* [Additional controls](residue-controls.csv). We deliberately shortened the batches, checking the results against known factors. This tested $r=2,4,6,8,14$, including the two all-negative tables of [note 07](07-counterexamples.md). These shorter runs are experiments outside the size guarantee of (7).
* One 122-bit control has ten primes. Modulo $719$, nine of them have square 1. The 1,024 divisors fill just two labels with 512 each, recorded as 153 each modulo 359. Only one denominator factor survives in that field. Other fields give degree ten. Of the 60 fields in the shortened run, 48 reached this degree and their product had 548 bits. All ten factors were recovered.

The counts for these tests were supplied by enumeration or known factorizations as specified in [the replay guide](REPLAY.md). No efficiency conclusion about generating the counts follows from the experiments. The proof of the batch bound and the arithmetic reconstruction is separate from the simulations.
