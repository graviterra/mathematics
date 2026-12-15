# Computing the grouped products by aligning local collision positions

Research derivation • 15 December 2026

The individual discriminants in [note 202](202-period-parity.md) were fixed before seeing the input. Here the polynomial whose roots collide depends on the input. There is also a way to retain the positions at which the collisions occurred, even when different primes chose different positions. This gives a direct deterministic implementation of **all** the grouped products $H_z$ of [note 196](196-interval-masses.md) in
$$
                     \widetilde O(N^{1/5})\,\operatorname{poly}(b,f)
$$
bit operations for the small coordinate systems there, where $b$ is the bit length and $f$ the conductor. The integer in the exponent is the input itself. This remains exponential in $b$.

The exponent and the central search are classical. We use [Harvey's exponent one-fifth algorithm, in particular Lemma 3.3](https://arxiv.org/pdf/2010.05450#page=6), following Lehman and Hittmeir. See also [Harvey and Hittmeir](https://arxiv.org/abs/2105.11105). The contribution in this calculation is to carry out the selection and verification on **mixed local positions** in the original ring and to return the desired products. It is not an improvement on the general factoring exponent. Intermediate gcds can themselves reveal factors. This is a separate direct implementation of the measurement, with a better exponent than the specific interval procedure of note 196.

## 1. A position can have different bits at different primes

Work at modulus $m$ dividing $N$. For public elements $r_0,\ldots,r_{B-1}$ whose pairwise differences are units modulo $m$, form
$$
 P(T)=\prod_j(T-r_j),\qquad P_h(T)=\prod_{j:\,\operatorname{bit}_h(j)=1}(T-r_j).
$$
For a public point $Y$, collect $d=\operatorname{sat}_m(\gcd(m,P(Y)))$. Saturation of $g\mid m$ means $\gcd(m,g^b)$. Every prime dividing $d$ has chosen a unique index $j_p$ modulo that prime. There is no reason for their indices to agree. This is a collision of the extra root of $(T-Y)P(T)$ with one of the old roots. The discriminant is $\operatorname{disc}(P)P(Y)^2$, with the first factor a unit.

An interpolation polynomial with value $\operatorname{bit}_h(j)$ at $r_j$ would give that bit modulo each prime. The following variant works at the full prime powers even if the collision itself is only modulo the prime. Take
$$
 g_h=\operatorname{sat}_d(\gcd(d,P_h(Y))),\qquad
 e_h=(d/g_h)((d/g_h)^{-1}\bmod g_h)\bmod d ,
$$
taking zero for $g_h=1$. The residue $e_h$ is 1 modulo every power in $g_h$ and 0 on the other powers in $d$. In particular $e_h^2=e_h$. These bits can be passed through an arbitrary Boolean circuit using $uv$, $1-u$ and $u+v-2uv$ for AND, NOT and XOR. The circuit sees $j_p$ independently in every component. To collect a true output bit $s$ take $\gcd(d,s-1)$.

For $K$ points the product and remainder trees for $P$ and its subsets cost $\widetilde O(B+K)$ ring operations. All polynomial divisions are monic, so the points need not be pairwise distinct. The subset evaluations need only the points with $d>1$. This implements the selection without a separate pass over $B$ possibilities for every giant step.

## 2. Removing small components in blocks

Set $B=\lceil N^{1/5}\rceil$. Remove primes through $B$ individually and record their maximal powers at the labels of the **prime bases**. Work on the remainder $m$. Use nodes $r_j=j+1$ and points $Y=-iB$ for $1\le i<B$. All differences are units. Process the blocks in increasing order, intersecting each collected part with what remains. A previously unseen prime in that block divides $iB+1+j_p$. This positive multiple has to be the prime itself, since a smaller multiple would have appeared earlier. The bits determine its label by ordinary modular arithmetic. Collect its full power in the appropriate class, possibly alongside other prime powers in the same class.

Now all remaining primes exceed $B^2$. Since $N\le B^5$, the remaining $M$ is one, prime, a prime square or a product $pq$ of distinct primes $p<q$. Handle the first three cases directly. The digit procedure works for any desired publicly computable prime label of polynomial circuit size and polynomially many possible outputs.

## 3. A scalar with distinct positions

On the two-prime remainder find $g$ with order at least $B$ modulo both primes, or obtain a proper split. For a base try successive powers through exponent $B-1$ and gcds of the differences from one. A proper gcd finishes this remainder. No hit certifies success. A first full hit gives the common order. The experiments succeeded with $g=2$ whenever this stage was reached.

For the general guarantee use successive prime bases through $b^8$, testing the initial gcd with $M$ as well. If all their orders are small and common, merge the known orders by the coprime power construction of [note 190, section 3](190-sparse-returns.md). Their lcm is the size of their subgroup at each prime field. It must exceed $B$ for all sufficiently large $b$. Indeed products of $k=\lfloor 3\log B/(2\log(b^8))\rfloor$ distinct such primes are at most $B^{3/2}<p$ and are distinct. Their number is at least $(\pi(b^8)/k)^k=B^{21/16+o(1)}$, by the prime number theorem and $B=\lceil N^{1/5}\rceil$. Handle bounded lengths directly. The cost is $B$ times polynomial factors. No bound on the least primitive root is needed.

## 4. A short relation forces a collision at the right prime

At $M=pq$ one has $\sqrt{M/B}\le B^2<p<\sqrt M$. Harvey's version of Lehman's estimate supplies positive $a,c$ with $ac\le B$ such that
$$
 0\le S-2\sqrt{acM}<\frac{\sqrt M}{4B\sqrt{ac}},\qquad S=aq+cp .
$$
For every such pair of coefficients define
$$
 h=\lfloor2\sqrt{acM}\rfloor,\quad
 u=\left\lfloor\sqrt{M/(16B^2 ac)}\right\rfloor,\quad
 K=1+\lfloor(1+u)/B\rfloor .
$$
Use $v=h+kB$, $0\le k<K$. The intervals $[v,v+B)$ cover every required integer, with harmless extra endpoints. Use nodes $r_j=g^j\bmod M$, $0\le j<B$, and giant points
$$
                  Y=g^{aM+c-v}\bmod M .
$$
Negative exponents, if needed, use the unit inverse. At the true $S=v+j$,
$$
                 aM+c-S=(p-1)(aq-c).
$$
Hence $Y=r_j\bmod p$. Exchanging $a,c$ and $p,q$ gives coverage at $q$ as well. The sum of the $K$ over all pairs is
$$
 O\left(B\log(2B)+\frac{\sqrt M}{B^2}
                       \sum_{ac\le B}(ac)^{-1/2}\right)
   =O(B\log(2B)),
$$
since the sum is $O(\sqrt B\log(2B))$ and $M\le B^5$.

A collision is necessary but may be accidental. For every nonempty point read the bits of $j$, add $v$ and test whether $S^2-4acM$ is a nonnegative square. The two roots of $Y^2-SY+acM$ must be positive integers. Try both assignments of one root to $cP$ and the other to $aQ$, requiring exact division and $P,Q>1$. Then $PQ=M$, so these are the two primes. Only keep an assignment at a component if the proposed $P$ vanishes at that component. This last check is a gcd of the integer represented by the mixed bits with the surviving modulus. It prevents assigning the complementary prime's label to the observed prime. All preceding checks use polynomial-size Boolean circuits on the bits of section 1. Take lcms across verified appearances within each label.

Every true prime is collected, and an accidental match can enter only after it too has exhibited a valid decomposition at the right component. Use the resulting class products $Q_v$ to form $H_z=\prod_{v:z\cdot v=0}Q_v$. The average and contrast identities of note 196 then apply. There is no restriction here on exponent divisibility because the small prime and prime-square branches use prime labels.

## 5. Evidence

[The original 14 products](aligned-masses.csv) reproduced all 434 masses and all previous profile digests. The multiplicative stage used 7,696 giant points, with 110 nonempty rows. Six rows contained different local positions. In 51 rows at least one local match did not survive exact verification. A row can contain both a valid and an invalid local position. At the 49-bit product this needed 777 nodes and 5,543 giant points, besides the small-component stage. These are workload counts, not timings.

[Ten additional tests](aligned-large.csv) included repeated powers and six products of primes generated with distinct deterministic seeds at widths 24 through 36 bits per prime. All 310 mass comparisons passed. At the largest input $3134005227317570298799$ the modulus has 72 bits, with $B=19917$ and 212882 giant points. Both prime bases received the same full label on that frame, so the 31 grouped answers there contain no proper factor. This distinction is important for interpreting a large successful measurement.

[Note 204](204-lifted-positions.md) considers a different way of reading positions without forming the subset polynomials. It replaces them by two related products at higher precision. Neither approach is a polynomial-time solution to the target.
