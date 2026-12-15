# Certifying the decision to skip a binary position

Research derivation and end-to-end check • 15 December 2026

[Note 277](277-residue-layers.md) bounded all primes that could ever spoil any entry. To move the dyadic cut we need a weaker assertion. An entire nonempty layer cannot disappear through too many different reductions.

## 1. The smallest member gives a public bound

Fix the current input $N$ and index $r$. Use $Y$ and $c$ from note 277, so $Y$ consists of distinct integers at least 3 and $P=\prod_{y\in Y}y\mid N^c$. Suppose every **accepted** field in a batch returned no occupied label up to sign. Let $Q$ be the product of these distinct field primes, omitting singular fields. Then
$$
                         Q>N^{3cr}\quad\Longrightarrow\quad Y=\varnothing .
$$
In fact suppose $Y$ has size $t\ge1$ and let $a$ be its smallest integer. At each field either $a$ has zero label or it has a partner $y\ne a$ with equal label up to sign. This makes $Q$ divide the positive integer
$$
               (a^r-1)\prod_{y>a}(y^r-a^r)(a^r y^r-1).
$$
Here the product runs over the other members of $Y$. Each pair costs less than $a^r y^{2r}$ because **the same smallest member** is used at every field. The entire expression is below
$$
                a^{rt}\prod_{y>a} y^{2r}\le P^{3r}\le N^{3cr}.
$$
The first inequality uses $a^t\le P$. This proves the implication and explains why the exponent does not grow with the number of primes. In the squarefree-divisor method the zero case at a selected prime would already make the field singular. Keeping it in the proof covers both methods.

The test uses neither $a$ nor $t$. For example an empty record at $N=45$, $r=2$, $q=7$ in the squarefree method is **false evidence of absence**. Both 3 and 5 have odd coordinates at $E=4$, and their squared residues 2 and 4 modulo 7 are inverse to one another. Both vanish from the parity result. At 11 the two classes are distinct. In particular a single unit test cannot replace the bound.

## 2. Verified early stopping in both directions

While a batch is collecting residues, apply the following rules.

* If every accepted field is empty, use the preceding certificate before doubling $E$.
* If at least one field has an occupied class, keep the CRT at maximum observed degree. Once it exceeds the coefficient bound, attempt the root recovery of note 277. Verify each proposed prime by primality, membership of the layer and divisibility into the current input. Even one verified prime permits removing its full power and restarting at 4. An unsuccessful attempt requires more fields. There is no need to claim that an early positive batch has revealed all members of the layer.

For a deterministic polynomial guarantee one can always use the batch from section 2 of note 277. Its surviving product exceeds the coefficient bound. If the layer is empty the entire batch, except possible unit failures, must still meet the new bound to use this particular early test. The original proof can certify absence at its own cutoff, or one can increase the exponent in (3) by $6br$ to satisfy both rules. The same supply proof applies. Early trials at a different $r$ can be capped and discarded before the guaranteed batch. Fields at different indices are never combined in one CRT.

The squarefree method needs no lower bound $\ell>b+1$ in an early batch. At each accepted field all local labels are nonzero and every geometric factor has length two.

## 3. Replay from prefixes

The [certified prefix census](certified-prefixes.csv) started at $E=4$ on all 1,758 inputs of [note 279](279-dyadic-prefixes.md). The supplier scanned positive $x<N/2$, retained the nonunits, and formed both required arrays. It used the two-prefix shift, the affine inversion, the derivative and the CRT. Every one of the 1,843 advances to a deeper level used the public empty certificate. All 2,471 successful removal stages used verified primes. No fact about the hidden factorization was needed to decide whether to move the cut. A separate check after recovery confirmed that each positive stage in this run happened to recover its full layer.

The trial index $r=2$ sufficed throughout. Of 37,294 fields, 2,593 were singular, 800 lost some labels and 33,901 had the full layer. The largest field prime was 503. The run used a maximum first width of 32 and a maximum stage $j=7$. It recovered 3,218 prime entries and all 54,498 masses. The actual supplier spent 26,477,044 gcd tests and recorded 28,511,136 affine array positions after the two-prefix conversion. These counts include repeats across fields. They measure this implementation, without any optimality claim.

The exponent bound for empty layers removes the need to reconstruct a high-degree polynomial just to justify a negative answer. It does not give the underlying nonunit parities in polynomial time. In particular the number of gcd tests in a direct prefix scan is still exponential in the bit length.
