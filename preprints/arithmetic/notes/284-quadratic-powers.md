# A hidden quadratic relation visible in the original input

Research derivation and finite checks • 15 December 2026

For $N=pq$ the public number $N$ reduces to $q$ modulo $p-1$. This can turn a short unknown relation on one cofactor into an efficiently searchable relation in the original integer. We will measure which parts of the construction are essential.

## 1. Two lists, one private relation

For an integer $K\ge1$ and a base $a$ consider
$$
              a^{2iN^2},\quad a^{2j},\qquad 1\le i,j\le K.      \tag{1}
$$
We may suppose $K<N^2$ here and in notes 285 and 288 whenever a difference with $N^2$ is used. Otherwise trial division is already polynomial in $K$. If some $p\mid N$ has $p-1\mid 2(iN^2-j)$, [note 283](283-shifted-cover.md) applies to these disjoint progressions. More generally it suffices for one base that the two lists meet at a prime and either miss at some other prime or lead to unequal order levels. A point whose row product has a proper gcd suffices on its own. The parameters $i,j$ are not input to the search. Computing all point products takes $\widetilde O(K+\log N)$ operations of modular size. The bases of the two progressions are obtained by binary powering. For $K$ polynomial in the bit length this computation is polynomial. A failure certifies no general impossibility.

Here is a deterministic family at $a=2$. Suppose
$$
 N=pq,\quad p=2\rho+1,\quad q=h\tau+1
$$
with $p,q,\rho,\tau$ primes, $\rho,\tau$ distinct and odd, and $p,q$ coprime to the measurement conductors. Assume
$$
 \begin{split}
  &iN^2=j\bmod\rho\quad\text{for some }1\le i,j\le K,\\
  &uN^2\ne v\bmod\tau\quad\text{for every }1\le u,v\le K,\qquad
                2^h\ne1\bmod q .
 \end{split}
$$
At $p$ the first equality forces a collision since $p-1=2\rho$. At $q$ the order of 2 has to be divisible by $\tau$, since any divisor of $h\tau$ not divisible by $\tau$ divides $h$. No collision at $q$ is possible. Hence a row product has gcd $p$ with $N$. This argument does not require $h,\rho,\tau$ to be known during the computation. [Note 285](285-full-collision.md) handles some of the cases of agreement at both primes.

## 2. A certificate against small linear relations

Choose $i,j$ coprime with $ij$ nonsquare. Any positive $u,v$ with $uN=\pm v\bmod\rho$ would give $iv^2=ju^2\bmod\rho$. Thus none exists for
$$
    1\le u,v\le A=\left\lfloor\sqrt{\frac{\rho-1}{\max(i,j)}}\right\rfloor .
$$
In this range the two sides are positive integers below $\rho$, and equality would make $ij$ a square. The same obstruction holds with $q$ in place of $N$. Since $2^2\ne1\bmod p$, the order of 2 at $p$ contains $\rho$. Thus even a fixed-base linear collision at this specific prime is excluded. This certificate says nothing about unrelated families of exponents or other factoring methods.

## 3. Constructed examples and actual averages

The [construction table](quadratic-inputs.csv) records the primes and relations used to produce the inputs. Set $p=2\rho+1$ with $\rho$ prime. Choose $q$ in one of the two classes satisfying $iq^2=j\bmod\rho$, searching for the indicated cofactor condition. This works in the recorded finite examples. There is no assertion about infinitely many safe primes. For the [measurement table](quadratic-search.csv) the search function received only $N,K$, using base 2 throughout. Construction and reference checks used the factors. It returned a proper row gcd on all eight inputs from 70 to 515 bits. The combined lists had 16,320 entries on each side representing 89,477,120 pairs.

At 515 bits $K=8192$. The lists encoded 67,108,864 pair comparisons. The hidden coefficients were 4436 and 5935. The linear obstruction at $p$ held through $3\,548\,023\,306\,426\,010\,869\,804\,236\,306\,262\,885\,042$. The search never enumerated that range. All eight examples had zero comparison hits modulo $\tau$.

For each recovered factorization compute the prime-label products $H_z$ of [note 196](196-interval-masses.md) for all 125 vectors in $\mathbb F_5^3$, using the least primitive roots at 11, 31 and 41. The test computes $\Pi=\prod_z H_z$ and all 31 plane products $\Pi_w$ and verifies each against the line product $T_w$ using
$$
                 \Pi_w^5=\Pi T_w^{100}.
$$
The powers encode the means exactly as $\log_2(\Pi)/125$ and $\log_2(\Pi_w)/25$. This is the actual average calculation after the split. The table stores the digest of the complete record. The [exact mean table](collision-averages.csv) gives each power of $p,q$ in these two products, labelled mean and plane respectively, together with the integer $T_w$. [Note 286](286-power-obstruction.md) gives the comparison with fresh products, including the failures. The performance of these constructed inputs cannot be extrapolated to uniform coverage.
