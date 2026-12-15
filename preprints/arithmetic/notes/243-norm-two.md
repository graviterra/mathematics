# Every modular root can occur in a short power of the form of norm two

Research derivation • 15 December 2026

A natural question after [note 237](237-failed-roots.md) is whether square-form rows have a special structure that forbids long-range sign conflicts. With freely chosen discriminants they are universal in the following precise sense. The theorem is about representation. Its forward direction **uses the given root**.

## Construction with a prescribed multiplier residue

Let $N>1$ be odd, $a>0$ a unit modulo $N$, $x^2\equiv a\bmod N$. Prescribe any unit $k_0\bmod N$. Choose a positive integer $e$ that is a power of two and $R=2^e>\max(4N^2,2a)$. We may use the least such $e$, or a common $e$ for an entire finite list. We construct a positive multiplier $k$ with
$$
       k\equiv k_0\bmod N,\qquad M=kN\equiv7\bmod8 .
$$
In the order of discriminant $-M$, let $I$ be the reduced class with leading and middle coefficients $(2,1)$. Then $I^{2e}$ has reduced leading coefficient $a$. The root obtained by squaring $I^e$ using note 237 is exactly $x$ modulo $N$ for $a>1$, with the boundary convention below for $a=1$.

Put $B_0=2Rx+N$, $k'=(4R^2 a-B_0^2)/N$. The latter is integral. Choose
$$
      t=(k'-k_0)(4B_0)^{-1}\bmod N,\qquad B\equiv B_0+2Nt\bmod 2N^2 .
$$
The inverse exists. Of the two representatives modulo $4N^2$ use the one equal to one modulo four, then center it. We have $|B|\le2N^2<R/2$ and $B\equiv 2Rx\bmod N$. Set
$$
       M=4R^2 a-B^2,\qquad k=M/N.
$$
Expansion gives the prescribed multiplier residue. Positivity follows from the bound on $B$, and $B$ odd gives $M\equiv7\bmod8$.

## Why the class power works

For $j=1,\ldots,e$ the ideal with leading coefficient $2^j$ and middle coefficient $B$ is the $j$th power of the same oriented prime over two. This follows directly from composition, since the leading powers multiply without content, and $B^2+M$ is divisible by $4R^2$. The condition $B\equiv1\bmod4$ selects $(2,1)$. At exponent $e$ the form $(R,B,Ra)$ is reduced since $|B|<R$ and $a\ge1$. If $a=1$ and $B<0$, the sign tie in reduction may negate $B$. In that boundary case use the explicit oriented representative $(R,B,Ra)$ before the final square to retain the exact root sign. Canonical reduction alone then gives the prescribed root up to a global sign. For $a>1$ there is no tie.

The square prior to reduction is $(R^2,B,a)$ because the third coefficient $Ra$ of the half is a multiple of $R$. One swap makes $a$ the new leading coefficient, and centering does not change it. Indeed $M/(4a)>R^2-R^2/(16a)>a$. The transported root is $B/(2R)=x\bmod N$. This proves the claim with the tie convention just stated.

The construction costs polynomial time in the bit lengths, as $e$ is at most twice the bit length of the maximum in the inequality. The class powering needs only $\log_2(2e)$ squarings. For distinct $a$ the resulting multipliers are distinct because $4R^2a-B^2$ ranges over disjoint intervals for different $a$. For a prescribed $a$, actually finding a multiplier realizing it by this rule without a root would itself recover a modular root by decoding, up to the harmless overall sign.

## An arbitrary number of interacting rows

For the [cycle checks](norm-two-cycles.csv) use $N=65$, $k_0=3$ and the first $m$ odd primes congruent to two modulo 65. Let $a_i$ be adjacent products cyclically. For $m\ge3$ their binary prime incidence is a cycle and every nonempty proper subset has a prime occurring exactly once. Take root two on every edge. In a second instance change the last root to 37, also a square root of four modulo 65. Both roots have positive Jacobi symbol. On all edges together the positive rational root is the product of the $m$ primes, congruent to $2^m$. The first instance gives a global sign. The second gives the ratio $37/2=51\bmod65$, yielding the divisor five. Every proper subset has zero kernel in either instance.

The tests run through 128 discriminants. [Note 244](244-support-size.md) gives a general polynomial construction without any prime-supply assumption and with even the root itself held fixed. These are constructed inputs. Their multipliers can be composite and much larger than $N$. This does not prove an obstruction on bounded prime references, or give a method of locating the desired root from $N$ alone.
