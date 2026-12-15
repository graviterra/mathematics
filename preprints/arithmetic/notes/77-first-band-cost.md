# Exact cost of a grouped zero test on every odd modulus in the remainder model

Research derivation • 14 December 2026

This extends [the rank theorem](76-prefix-rank.md) to repeated primes, arbitrary numbers of prime factors and the **single zero bit** that the reconstruction actually uses. The restrictions on the information model remain essential.

Let $N>1$ be odd, $p$ its least prime factor and $K$ the first dyadic integer reaching $p$. For the present theorem these parameters are fixed and can even be given to the measurement designer. Let $F$ range over monic degree-$N$ polynomials modulo $N$ with constant coefficient one, reflection symmetry and $F'=0$. As before, one may request full remainders by any monic moduli, paying the sum of their degrees, or evaluations charged by algebra rank. All questions concern determining an answer throughout this class.

Fix any subset $I\subseteq\{1,\ldots,K\}$, including for example one remainder class. Put
$$
        P=\{s:s\mid N,\ s\text{ prime},\ s\in I\},\qquad
        D_s=\min\left(s+1,\frac{N/s-1}{2}\right).
$$
Write $Z_I(F)=\sum_{j\in I}[X^j]F$. If $N$ is prime the entire row is forced to be $1+X^N$ and all costs are zero. For composite $N$ the following hold.

1. The least worst-case cost of recovering all the indicated coefficients, the sum $Z_I(F)$, or just the bit $[Z_I(F)=0]$ is the same in all three cases. It is $\max_{s\in P}D_s$, taken as zero for the empty set.
2. When $P$ is nonempty, the least cost on the actual row $A=(1+X)^N$ of certifying that $Z_I(A)\ne0$, using answers that establish this for every row consistent with them, is $\min_{s\in P}D_s$.
3. If $N$ has at least three prime factors with multiplicity, then $D_s=s+1$ for every such $s$. Thus the cost for the complete first prefix is exactly one plus the largest prime factor in that interval.

A certificate in part 2 is judged within the specified row class. With the formula for the actual row known, [note 76](76-prefix-rank.md) already proves nonvanishing when $P$ is known to be nonempty. The distinction matters when interpreting this result.

## 1. Why one prime can be varied independently

For a composite, all positive positions through $K$ that can be nonzero are primes $s\mid N$. Indeed $K<2p$, and $j[X^j]F=0$ forces a unit position to vanish. At position $s$ the coefficient is a multiple of $Q=N/s$. The subgroups of such multiples for different $s$ are independent by reducing at the corresponding full prime powers.

For a particular $s$ set $d=(Q-1)/2$. Use any collection of probes of total degree less than $D_s$. Apply the calculation of section 3 of [note 76](76-prefix-rank.md) over $\mathbb F_s$, with the odd integer $Q$ playing the role of $q$. The calculation of invisible differences used only its oddness. There is a polynomial
$$
                H(X)=\sum_{i=1}^d c_i (X^i+X^{Q-i}),
                         \quad c_1=1
$$
whose $s$th power vanishes modulo every probe reduced modulo $s$. Lift its coefficients to arbitrary integers. Then
$$
                        E_s(X)=Q H(X^s)\pmod N
$$
is invisible modulo all the original probes, since monic remainders commute with reduction and $Q s=N$. This works even if $s\mid Q$. The polynomial has zero endpoints, reflection and zero derivative. Its positive prefix through $K$ consists of exactly $Q X^s$, since $2s>K$. Multiplying by any integer allows every possible change at that one position.

For the worst-case lower bound start with $1+X^N$ and choose a prime attaining the maximum. Any cheaper transcript leaves the alternative with $E_s$ added, changing the zero bit. For the actual-row certificate lower bound start with $A$. If the cost is below the minimum, construct the differences on the very same transcript for every $s\in P$. Subtract their sum. By (1) of note 76 all indicated coefficients now vanish, although every answer is unchanged. These arguments apply to adaptive transcripts.

## 2. Attaining the bounds

If $N$ has at least three prime factors counted with multiplicity, $Q\ge p^2$. For $p\ge5$ this gives $d\ge2p>s$, and when $p=3$ the only possible prime in this interval is 3 and $d\ge4$. Consequently $D_s=s+1$. For the worst case use $X^{1+\max P}$, which returns every queried position. For the actual-row certificate use $X^{1+\min P}$. A single nonzero component forces the sum to be nonzero.

If $N=pq$ with $p<q$ prime and only one prime selected, the witnesses of note 76 apply with the selected prime as characteristic. They use $X^{s+1}$ if $d>s$, $X^d-2$ if $d<s$, and $X^s-X-1$ if $d=s$. When $s=3$ and $d=2$, use $X^2-X-1$ over $\mathbb F_3$ instead. This quadratic is irreducible with root product $-1$, so its two distinct roots have different images under inversion pairing. The witness for $d=s$ also works at 3 by its displayed proof.

When both distinct primes are in the interval, $q<2p$ and $p\ge5$. A single probe $X^{(q-1)/2}-2$ attains the larger of the two costs simultaneously. In both fields its degree is below the characteristic and each root gives a distinct inversion class. Thus it meets the two rank requirements. For the cheaper nonzero certificate use the witness for the smaller cost alone.

Finally take $N=p^2$. All interior differences are supported on $jp$ for $1\le j<p$, and their coefficients are multiples of $p$ because the derivative vanishes modulo $p^2$. Hence the entire difference is $pH(X^p)$ as above, and recovery reduces exactly to the field computation. Use $X^{(p-1)/2}-2$ for $p\ge5$. At $p=3$ the single evaluation at 1 works because the sole difference basis element evaluates to 2 before multiplication by 3.

## 3. Checks

The [all-input table](prefix-all.csv) covers all 340 odd composites through 1023. It includes ten prime squares, 133 inputs with at least three prime factors counted with multiplicity and 21 with more than one prime in the first interval. For the full first prefix there were 361 primary positions. Upper witnesses were checked by field rank for products of two primes and by the truncation degree otherwise.

For the lower checks select the least prime in the two-factor case and the largest crossed prime otherwise. With $D$ the predicted worst-case cost, the rank test at $X^{D-1}-2$ whenever $D>1$ left the selected coordinate free. Separately a concrete invisible difference modulo $(X-1)^{D-1}$ changed the scalar on all 340 inputs. This check uses repeated roots as well as repeated primes. The proofs apply to all probes and subsets, while these finite tests concern particular probes and the whole interval. See [the replay details](REPLAY.md).

The [certificate check](prefix-certificates.csv) then visited all 382 nonempty subsets of the prime positions over these inputs. It tested the witness for the least cost in each subset. At one degree less, an explicit simultaneous perturbation turned the nonzero sum on the real row into zero without changing the measured remainder at the chosen power of $X-1$. In 21 cases the least certificate cost was strictly below the worst-case cost.
