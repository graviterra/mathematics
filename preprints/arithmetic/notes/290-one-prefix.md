# One prefix per modulus, including the deep stages

Research derivation and finite checks • 15 December 2026

The inversion in [note 289](289-short-prefixes.md) only uses parity and the two numerators modulo $q$. This gives a single-prefix alternative. It also gives an explicit upper bound on how much of the cycle needs to be visited at high dyadic depth. It leaves the worst case exponential in the input bit length.

## 1. Packing the two observations

Let $j$ be the least positive odd integer congruent to $E\bmod q$ and let $w=q+2$. Then $jw$ is odd and $jw\equiv2E\bmod q$. If $jw<E$ and $\gcd(w,N)=1$, ask only for the array of nonunit parities in
$$
                 0<x<jwN/E,\qquad x\bmod wqK .                   \tag{1}
$$
Folding gives the second array of note 289. Selecting the cells divisible by $w$ and dividing the indices by $w$ gives the first. This works because $\gcd(wy,N)=\gcd(y,N)$. If $w$ has a nontrivial gcd with $N$, split at that gcd first or handle the polynomial-size case $N\mid w$ by trial division. The two arrays now give (2) of note 289. The full signed table also suffices for the variant of [note 281](281-signed-sums.md) selecting any single level $c\mid N/\operatorname{rad}N$. For that variant replace $d$ by $cd$ in the proof. The ratio $N/(cd)$ is integral, the sign count still has even parity, and the derivative ignores the common multiplier. The nonunit complement step is only used for ordinary nonunit data.

For an unconditional reduction at every valid stage, take the following options.

* If $E>4q(q+2)$, (1) uses less than the first half.
* Otherwise use only $0<x<N/2$ and period $(E/2)qK'$ with $K'$ as in [note 278](278-affine-cycle.md). Fold to $qK'$ for the half-cycle array and take multiples of $E/2$ for the $N/E$ array. Here $E/2$ is a unit of polynomial magnitude. Apply [note 279](279-dyadic-prefixes.md).

For a common comparison, the largest position required is less than or equal to
$$
              N\min\left(\tfrac12,\frac{2q(q+2)}E\right).
$$
The two-prefix option using the least representatives separately can use the analogous bound with $2q$ in the numerator by switching at $4q$. A single prefix means one endpoint and a polynomial-size array **per auxiliary modulus**. Different moduli may require different endpoints. A shared half-cycle scan for many fields can be cheaper than running many separate scans.

In the deep case take $K=W$ of [note 276](276-layer-derivative.md) for each prime $q=r\ell+1$ of [note 277](277-residue-layers.md). Each cell $(a,i)$ gives the signed divisor residue $a\bmod q$ and $C-Ei\bmod EK$. Its label is the log of the former reduced modulo $\ell$, and the latter gives the logarithm in the dyadic subgroup. Add each bit to the indicated projected cell. This supplies the squarefree-divisor array without any extra precision for the first inversion. The derivative, CRT reconstruction and empty-layer test then apply unchanged. A supplied factorization also computes each answer in polynomial time. For (1) convolve the signed residues and signs of the squarefree divisors modulo $2EwqK$. Only $O(wqK)$ cells are possible because each divisor is $\pm1\bmod E$. The extra factor two records parity of full periods. Each positive divisor residue gives $N/d$ modulo this modulus by modular division, since $N$ is odd and coprime to $wqK$. It therefore gives $\lfloor jwN/(Ed)\rfloor\bmod 2wqK$. This suffices to add the multiples of $d$ to the unit array.

In particular this is a deterministic polynomial reduction both ways on the stated promises. It does not assume the inputs have two prime factors, or a polynomial bound on the number of squarefree divisors. The missing operation is an efficient supply of (1) and its shallow-stage companion. In a direct scan most tested integers are units.

## 2. Checking the inversion without assuming prime moduli

The [short-prefix table](short-prefixes.csv) contains 484 configurations on 67 deliberately chosen integers. Each was computed by scanning gcds, passing only parity arrays to the inversion, and checking every signed cell against squarefree divisors generated independently from known factors. There were 338 two-endpoint checks and 146 single-prefix checks. The cases include 222 with $C=-N$, 253 with both signs among the primes, 45 with a repeated prime, 154 at composite $q$ and ten with $K>E$. All agreed. On four rows all the bits were zero despite four terms in the table. A correct distribution can lose individual primes by parity cancellation.

At the 127 rows using $q=7,11,29$ we also compared the projected array to direct convolution. Of these, 52 were singular, 23 returned no label, and 52 returned at least one label. Every output, including absence, agreed with the prime-level reference. The table uses $-2$ for a projection not attempted and $-1$ for singularity.

The sum of positions visited across configurations was 38,280,465. The sum of the corresponding half lengths was 3,024,788,442. This second figure is a computed comparison, not a second run. The filters on scan cost and the reuse of the same inputs matter. In particular 91 rows used at least the half length. These checks exercised the formulas even where the switch above would choose the shorter alternative.

## 3. An end-to-end test with the depth withheld

For a separate test provide the search with only $N$. Use possible powers of two $E\ge8$ dividing $N-1$ or $N+1$ in descending order, requiring $E-1\le\lfloor\sqrt N\rfloor$. This condition is necessary for a valid stage on a composite. Try $q=3,5,7$ and a small power of two $4\le K\le64$. Require
$$
                   qEK>2\lfloor\sqrt N\rfloor .
$$
This last inequality is a **test restriction**, not a requirement of note 289. Use the two least odd numerators if both are below $E$. Each occupied cell now has at most one positive candidate at most $\sqrt N$ up to sign. Recover it by CRT, verify prime divisibility, remove its full power and repeat. A wrong guess of the stage may give inconsistent equations or a spurious table. Only a verified prime is removed. A formally consistent array does not prove that the stage was valid.

The [initial run](prefix-guesses.csv) finished 65 cases and left 961 and 36,481 on the other two. Both are prime squares. The [second run](prefix-recovery.csv) handles prime squares explicitly and factored all 67 cases. It used 173 attempted inversions, 98 rejected by the checks, 73 prime removals from table candidates, and 15,437,304 gcd tests to form the data. In retrospect 98 attempts lacked the promise. This numerical agreement is no general test for the promise. The largest $K$ used was 32. For the 50 products coprime to 11, 31 and 41 the recovered factors gave all 1,550 exact direction comparisons, checked against the factor references using the [mean convention](284-quadratic-powers.md). Inputs divisible by a conductor were used for the factor check only.

For example at $N=197633$ the search tried $E=256$, $q=3$, $K=4$, with numerators 1 and 5. Scanning through 3,860 provided the data. This is a different configuration from the $q=29$ illustration in note 289, with the same input. A direct search through numbers $\pm1\bmod256$ would be cheaper on this example. These tests isolate the operation of the new inversion. They do not show an advantage over that elementary method, or any method to ensure large $E$ for arbitrary inputs.
