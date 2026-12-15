# A deterministic descent using ordinary residue parities

Research derivation and finite checks • 15 December 2026

**Theorem.** It suffices to answer the following questions on odd integers $N>1$ during a deterministic polynomial-time reduction. Start with $E=4$. When advancing to $2E$ every prime divisor of the current input is guaranteed to be $1$ or $-1$ modulo $2E$. For each question let $q=r\ell+1$ and $W$ be as in [note 276](276-layer-derivative.md). The bit requested is
$$
 \#\{d\mid N:\ d^r=g^{ru}\bmod q,\quad
                   d=\pm(1+E)^t\bmod EW\}\pmod2.                 \tag{1}
$$
One can instead count only the divisors of $\operatorname{rad}N$. Either version recovers the entire factorization and [the required averages](194-direction-contrast.md). A supplied factorization answers all promised questions in deterministic polynomial time. This is an equivalence on the promised queries. The complete sequence may use residual inputs after removing prime powers.

The parameters $q,\ell,r,W$ have polynomial magnitude in $b$, the current bit length. The integer $E$ has polynomial bit length and can have exponential magnitude. Only $W$ signed residue classes modulo $EW$ occur at the stage. Each question in (1) is a union of at most $2r$ ordinary residue classes modulo $qEW$. At $E\ge W$ the congruence uses just $(1+E)^t=1+Et\bmod EW$. This reads a short block of bits above the common low bits in the signed representative.

## 1. Reconstructing the layer without matching residues

Use $c=2$ for ordinary divisors and $c=1$ for squarefree divisors. Denote the layer of [note 276](276-layer-derivative.md) by $Y$. Then
$$
             \prod_{y\in Y}y\mid N^c .
$$
For even $e\ge2$, the two exponents at one prime sum to $e+2\le2e$. No other bound on multiplicities is needed. At an accepted field the decoder returns the occupied nonzero classes $\pm v(y)$ of odd multiplicity. Each such class $u$ gives $g^{ru}+g^{-ru}\bmod q$. The number of occupied classes is at most $|Y|$, with equality exactly if no label is zero and no two agree up to sign. At equality the field determines the reduction of
$$
        P(Z)=N^{cr}\prod_{y\in Y}(Z-y^r-y^{-r})\in\mathbb Z[Z] .
$$
Integrality follows from the product divisibility. The sum of absolute coefficients is at most
$$
  N^{2cr}\prod_{y\in Y}(1+y^{-r}+y^{-2r}) < \tfrac32 N^{2cr}.
$$
Indeed $r\ge2$ and the integers $y$ are distinct and at least three. Bound by the product of $(1-u^{-2})^{-1}$ over successive integers from 3 to the largest $y$. It telescopes to less than $3/2$. For empty $Y$ the bound holds directly.

Keep the maximum observed number of occupied classes and combine precisely those fields by signed CRT. If this maximum is $|Y|$ and their product exceeds $3N^{2cr}$, all coefficients are determined. The next section guarantees both conditions. The exponents $r$ must be common in the batch.

All roots are real and positive with integer parts exactly $y^r$. Recover the integer parts by bisecting $[1,N^{cr}+1]$. The number of roots above an integer $z$ is the sign variation of the nonzero coefficients of $P(Z+z)$. Descartes gives the upper bounds on either side and, with only real roots and none at zero, they must be exact. No two roots share an integer part. Take exact integer $r$-th roots and retain the prime results. Verify divisibility and remove their entire powers. If the degree is zero, all primes obey the stronger congruence and $E$ may safely double. If any primes were removed, restart at 4 on the residual integer. The number of removals and the depth at each input are bounded by its initial bit length.

## 2. A public cutoff that detects empty layers

For a single batch require $\ell>b+1$. Define for the proof only
$$
  B=\{p:p\mid N\}\ \cup\
       \{p^{e+1}:p^e\parallel N,\ e\text{ even}\}.
$$
This contains every possible $Y$ in both versions. Its cardinality $t$ is at most $b$ since each double entry uses at least two copies of its prime. Its product divides $N^2$. Exclude primes dividing
$$
  N\prod_{y\in B}(y^r-1)
       \prod_{\{y,z\}\subset B}|y^r-z^r|\,(y^r z^r-1).          \tag{2}
$$
No factor vanishes. In a remaining field the first coordinates of all $B$ are nonzero, distinct up to sign and the local geometric sums are units since $\ell>e+1$. Every layer is therefore measured at full size. Each pair costs at most $2r\log_2(yz)$ in the logarithm of (2). The log of the product is bounded by
$$
   b+2br+4(t-1)br\ \le\ 4b^2 r .
$$
A sufficient public condition for a group of distinct primes at the same $r$ is
$$
          \prod q > 2^{4b^2r+4br+2}.                            \tag{3}
$$
After removing all potential losses the surviving product exceeds $3N^{4r}$. All those fields are usable at every valid depth of this input. A dropped or smaller field never increases the occupied count. A nonempty layer cannot be mistaken for an empty one.

For polynomial supply use the argument of [note 27, section 6](27-residue-counts.md). The needed analytic input is [Baker–Harman as stated by Kurlberg and Pomerance, Lemma 19](https://math.dartmouth.edu/~carlp/PDF/par11.pdf#page=13), which gives a positive proportion of primes $q$ for which $q-1$ has a prime factor above $q^{0.677}$. Double $X$ from eight and group primes $q\le X$ by $r\le X^{1/3}$ with prime $\ell=(q-1)/r>b+1$ and $\ell^2>q$. Stop on (3). For $X$ between $b^7$ and $2b^7$ and sufficiently large $b$ the cited primes above $\sqrt X$ have total log weight $\gg X$ and meet all the constraints. If every group failed, their total log weight would be $O(b^2X^{2/3})=o(X)$. The same comparison as $X$ grows gives termination at each fixed $b$. Thus the stopping bound is polynomial. There is no need to recognize the product (2) or to assume a supply with $r=2$.

## 3. Reverse computation and a complement saving

With factors supplied, convolve the local exponent lists on $\mathbb Z/\ell\times\mathbb Z/W$ over the binary field, using $k=0,\ldots,e$ or $k=0,1$ respectively. The promised congruences make this legal throughout. The number of states is polynomial even when the full period exceeds $N$.

For ordinary divisors let $u_0=v(N)$ and $t_0=h(N)$. The complement $d\mapsto N/d$ pairs cells by
$$
               (u,t)\mapsto(u_0-u,t_0-t).
$$
There are two fixed cells if $t_0$ is even and none otherwise. In a fixed cell every contribution cancels except the square root of $N$, if integral and in the cell. Thus at most $(W\ell-2[t_0\text{ even}])/2$ bits have to be requested. This uses only information already computable from $N$. The analogous center for squarefree divisors would involve the radical, which we do not assume known.

## 4. Finite results and limitations

The [ordinary divisor census](residue-layers.csv) scanned through the square root of each current input. On 1,758 odd inputs through 4,095 coprime to 11, 31 and 41 there were 4,314 stages, including 2,471 nonempty ones. The decoder read 3,488 integer entries, of which 3,218 were primes. Across 50,398 local arrays, 476 were singular and 210 more lost labels. The remaining 49,712 were complete. All 54,498 reconstructed masses agreed with the reference products. Complement symmetry reduced the required array positions from 125,471,228 to 62,707,423. The replay generated the full arrays to audit that saving.

The test used a shorter batch at $r=2$ and separately checked the recovered layers and every local projection against factorization. The finite stopping condition only guaranteed coefficient size given full degree. It is (3), not these shorter stopping points, that proves the absence of hidden losses in the general algorithm. No polynomial-cost method for supplying the parity arrays from $N$ has been established. [Note 278](278-affine-cycle.md) derives them in the squarefree case from a different family of unweighted counts.
