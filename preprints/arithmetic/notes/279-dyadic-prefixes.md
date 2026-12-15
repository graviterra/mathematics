# Two dyadic prefixes of ordinary nonunits suffice

Research derivation and finite checks • 15 December 2026

For an odd current input $N>1$, define a plain parity question
$$
   P(N,D,M,u)=
   \#\{0<x<N/D:\ x=u\bmod M,\quad\gcd(x,N)>1\}\pmod2 .
$$
Ask it for $D=2$ and $D=E$, where $E\ge4$ is a power of two and every prime divisor is $\pm1\bmod E$. The period $M=qK$ has polynomial magnitude in $b=\operatorname{bitlength}(N)$. No denominator of the form $N/c$ or arbitrary choice of interval endpoints is required. $E$ itself can grow exponentially.

**Result.** These questions on promised inputs and integer factorization have deterministic polynomial-time reductions in both directions. In particular they suffice for [the exact averages](194-direction-contrast.md), for arbitrary multiplicities. The algorithm maintains the promise by starting at 4 and proving absence at a level before increasing $E$. It may remove prime powers and ask again on the residual input. The result is independent of a generalized Riemann hypothesis or a conjecture on primes in progressions. The analytic supply used in the proof is the published large-prime-factor estimate cited in [note 277](277-residue-layers.md).

## 1. One moving cut, with known sign

Choose $\eta\in\{1,-1\}$ with $N=\eta\bmod E$ and put $C=(N-\eta)/E$, $s=\eta C$. Then
$$
          \gcd(1+Et,N)=\gcd(t-s,N)
$$
because $Es=\eta N-1$. Write $U_D(X)$ for the polynomial of **units** in the stated positive prefix, over the binary ring $X^M=1$. The bits $P$ give it by adding the unrestricted progression lengths. Write $U(X)$ for the entire unit cycle. Reflection gives
$$
         U(X)=U_2(X)+X^N U_2(X^{-1}).
$$
Now the affine unit cycle of [note 278](278-affine-cycle.md) is precisely
$$
    \boxed{\quad B(X)=X^s\big( U(X)+(1+X^N)U_E(X^{-\eta})\big).\quad}       \tag{1}
$$
For $\eta=1$, translating the interval of indices by $-s$ replaces $N-C,\ldots,N-1$ by $-C,\ldots,-1$. These are the two copies of the reflected prefix. For $\eta=-1$, the translated interval replaces $0,\ldots,C-1$ by $N,\ldots,N+C-1$. The zero residue is a nonunit and $C-1=\lfloor N/E\rfloor$. This explains both the orientation and the strict endpoint. Each operation on the length-$M$ array takes polynomial time. Substitute $X=YV$ to use note 278.

## 2. The reverse and why the promise matters

A supplied factorization gives the literal answers. By inclusion-exclusion modulo two the unit terms are the sum over squarefree $d\mid N$ of the contributions of $x=dk$. For $D=2$ or $E$ there are
$$
             \left\lfloor \frac{N/d}{D}\right\rfloor
$$
positive multiples in the prefix. Compute the parity distribution of $d$ modulo $2EM$ by group convolution with factors $1+[p]$. The support has size at most $4K(q-1)$, because each divisor is $\pm1\bmod E$. Within each residue, modular division of $N$ by $d$ gives $N/d\bmod 2DM$, and then integer division by $D$ gives the length modulo $2M$. This is enough for the contribution of the multiples in every residue class. The unrestricted length in each residue is elementary. Without the stage promise the group support bound would require a different argument.

For squarefree divisors the derivative returns only the primes in the current layer. Thus the algorithms of notes [276](276-layer-derivative.md), [277](277-residue-layers.md) and [278](278-affine-cycle.md) after (1) give the forward direction. In particular the number of different prime divisors is unrestricted. [Note 65](65-small-grid-factoring.md) had an unweighted result for a sparse list, and [note 199](199-mixed-floor-parities.md) used an additional supply assumption for its general hit strategy. The new query family changes the available data by allowing a cut at the current dyadic depth. It does not establish the same general conclusion from the original unshifted small-period floor data.

## 3. What happened in the checks

The [cycle census](affine-census.csv) used actual gcd calls on all positions $0\le t<N$ before comparing with a factorization. The decoder recovered 3,218 prime entries on 1,758 inputs in 4,314 stages, of which 2,471 had primes. Of 33,744 fields, 2,585 failed the unit test and 800 more lost labels. All 30,359 complete fields had the correct projected label sets. The intermediate reduced squarefree distribution was checked in **every** field, including the failures. For 1,417 fields the first inversion needed a larger width than the derivative. All 54,498 mass comparisons agreed with the reference products. The same input range underlies [the ordinary divisor test](residue-layers.csv). These are paired tests and do not double the number of distinct inputs. As there, the runs use smaller batches with the layers verified retrospectively.

The [prefix stress test](prefix-conversion.csv) built (1) from proper nonunit counts on 140 configurations over 21 integers. Every bit matched a separately scanned affine cycle. The recovered reduced table matched squarefree convolution in all 140. Of these, 47 required positive precision loss in the first inversion and 39 used more than one polynomial component. Fifteen had singular squarefree distributions. The largest input was 786,433 and the largest $E$ was 262,144.

For $197633=257\cdot769$, take $E=256$, $q=29$, $\ell=7$ and $r=4$. The two cutoffs keep $x\le98816$ and $x\le772$. The latter includes exactly $257,514,769,771$ among the positive nonunits. Both hidden primes leave the common pattern here. The shift has $s=772$. The affine period is $29\cdot16=464$. The two polynomial components have maximum loss two. Width eight survives and the derivative gives two classes. The smaller fields 7 and 11 were singular at the same stage. This is an example of the local test, not a claim that this single observation proves full recovery.

## 4. What remains to be generated

The direct affine census used 49,245,762 gcd calls. Its scan costs up to $N$ tests per field. The prefix construction can reuse the same scan for many periods but still visits up to half the input. Each residue array is small. Efficient evaluation of its entries from $N$ remains unresolved. In particular no polynomial-time method for general factoring or for the original averages has been obtained here.
