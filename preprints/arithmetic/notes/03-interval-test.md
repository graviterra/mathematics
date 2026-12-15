# Reading two coefficients by a short interval

The objective is the bit $[N\mid C_iC_j]$, where $C_i=\binom{2^i}{2^{i-1}}$. This note gives direct, unconditional algorithms for some input families. There is no expansion of either coefficient.

## A necessary condition for a missing contribution

Take $N$ odd, $b=\operatorname{bitlength}(N)$, $1\le i<b$ and $j=b$. Write

$$
 B=2^b,\quad A=2^i,\quad E=B-N,\quad \delta=E-A,\quad R=B/A.
$$

Here $E$ and $\delta$ are odd, $0<E<N$ and $0<A<N$. For every prime power $D=p^h$ dividing $N$, the contribution at level $h$ to $\nu_p(C_iC_b)$ is

$$
 c(D)=(\lfloor A/D\rfloor\bmod 2)+1-(\lfloor E/D\rfloor\bmod 2).
$$

Indeed $B=N+E$ and $N/D$ is an odd integer. Thus $c(D)=0$ requires an even quotient at $A$ and an odd quotient at $E$.

**Interval theorem.** If $c(D)=0$ then there is a multiple $T$ of $D$ strictly between $A$ and $E$. It is odd when $\delta>0$ and even when $\delta<0$.

When $A<E$, the first multiple after $A$ has odd multiplier. When $E<A$, the first multiple after $E$ has even multiplier. Neither $A$ nor $E$ can be divisible by $D>1$ since $A$ is a power of two and $\gcd(E,N)=1$.

**Consequences.**

1. If no indicated integer has nontrivial gcd with $N$, then $N\mid C_iC_b$. Every prime power level up to the required exponent contributes at least one. Higher levels cannot subtract.
2. For every admissible odd $N=2^b-2^i\pm1$, the answer is **yes**, with no primality or squarefreeness assumption. The open interval is empty.
3. For distinct odd semiprimes and $|\delta|\le\operatorname{poly}(b)$ this decides the predicate in deterministic polynomial time. Scan the indicated parity in the interval. Any gcd greater than one is strictly below $N$, and reveals both primes. Apply the local digit formula from [the signature note](01-signatures.md). With no gcd hit use consequence 1. Check a possible prime square by integer square root.
4. This test is one-sided before resolving a gcd hit. In particular the existence of a multiple in the interval does not prove a negative answer. A contribution of two elsewhere or a contribution from a higher prime power can compensate for a zero.

## A second bound for unrestricted multiplicities

Put $T=A+c$. A missed prime power divides $N$ and $T$ and therefore divides

$$
 (R-1)T-N=(R-1)c+\delta.
$$

The right side is nonzero because $c$ and $\delta$ have the same sign. Its absolute value is at most $R|\delta|$. Also $D\le E$ because the quotient at $E$ is odd. Thus every deficient prime lies below or at

$$
 L=\min(E,R|\delta|).
$$

Trial division for primes through $L$ and evaluating the local valuations of the primes found decides the problem. If $L$ is polynomial in $b$ this is polynomial time for **all** odd inputs in that family, even those with repeated factors. The bound can be exponential in general. For $\delta=\pm1$ the empty interval gives the faster proof even when $L$ is large.

For $i=b$ alone, if $E$ is polynomially bounded the same trial division through $E$ works. Every $p^h\mid N$ larger than $E$ gives odd $\lfloor B/p^h\rfloor$.

## Checks

Exhaustive range: odd $3\le N\le 65{,}535$, all $1\le i<b$ with $|\delta|\le129$. Actual binomial residues served as the independent comparator. In the local audit each $p^h\mid N$ was checked for its required multiple, the sign, and the bound. Primes were included as controls.

| Measurement | Count |
|---|---:|
| Input pairs | 9,584 |
| Distinct odd semiprime cases | 3,694 |
| Empty-interval cases | 225 |
| Positive decisions certified by no gcd hit | 3,004 |
| Cases with a gcd hit | 6,580 |
| Actual negative answers | 1,209 |
| Missing levels across all cases | 4,242 |
| Cases with $L\le b^2$ | 5,405 |
| Mismatches in the complete small-prime decision | 0 |

Examples where a gcd alone would mislead: $N=1003=17\cdot59$, $b=10$, $i=6$ has $E=21$, $A=64$, and $T=34$ shares 17 with $N$. The full predicate is true. At $N=1079=13\cdot83$, $b=11$, $i=10$ we instead get a negative answer. Both examples were checked by explicit arithmetic.

The bounded families in this note cover a narrow part of the requested input range. The interval can occupy a constant fraction of $N$. That cost cannot be treated as polynomial in $b$.
