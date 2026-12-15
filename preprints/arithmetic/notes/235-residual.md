# Why the 111-bit example also admits a simpler search

Research control • 15 December 2026

The five [stride multiples](class-strides.csv) have gcd
$$
 T=578531235984484=2^2\cdot19\cdot37\cdot677\cdot1307\cdot232513 .
$$
This is exactly the order of $I=(3,1)$ in discriminant $-2017446466392555580810906329815699$. Indeed $I^T=(1,1)$, and deleting any one prime gives the following reduced pairs. Checking the small primes and their product suffices for the order proof.

| Deleted prime $q$ | Leading coefficient of $I^{T/q}$ | Middle coefficient |
|---:|---:|---:|
| 2 | 22604335956913455 | 5135907886585049 |
| 19 | 19593847150991847 | 19123326705404833 |
| 37 | 18556053779933997 | −17869471334531827 |
| 677 | 20829908744607285 | −18401871474231541 |
| 1307 | 14603977422213367 | −6053803395216617 |
| 232513 | 2802075175795193 | 923897329768303 |

For $q=2$ the outer form coefficients tie. Twice the leading coefficient less the middle one gives 40072764027241861. The gcd of the first two multiples already gave $2T$.

## A control that does not use those multiples

[Schnorr and Lenstra](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984c/artc.pdf) describe the classical two-stage strategy using an exponent built from small primes and a search for a remaining order. Here is the bounded variant tested. The bounds were chosen after inspecting the example. The algorithm takes only $N$, a seed determined from it and the prescribed bound.

Take $B=b$ or $b^2$, $L_B=\operatorname{lcm}(1,\ldots,B)$ and $A=2^{b+2}\operatorname{oddpart}(L_B)$. Compute $J=I^A$. Its order is the odd part of the seed order divided by the gcd of that odd part with $L_B$. Compute the first return of $J$ up to $B^2$ using a table of $J^j$, $0\le j<B$. If a return occurs during construction, use the first one. Otherwise compare $J^{iB}$ for increasing $1\le i\le B$ with the table. Equality gives $d=iB-j$. The possible positive differences cover $1,\ldots,B^2$ in consecutive blocks, and the stored entries are distinct. Hence the first match gives exactly the residual order if it is within range. Use $Ad$ in [note 229](229-reduced-powers.md). The bound is polynomial in $b$ for these choices of $B$, including the cost of representing $A$. Exhaustion is an allowed failure.

At $b=111$, $B=b^2=12321$, the only residual prime is 232513. The test returned this number and a proper factor. It used an exponent built from a 17,731-bit lcm and 12,339 table and giant-step products under the [replay convention](REPLAY.md). Thus there was a simpler explanation for the success on this control. No comparison of wall times is intended.

| First odd seed on the 104 products | Splits | Roots | Residual out of range |
|---|---:|---:|---:|
| $B=b$ | 24 | 14 | 66 |
| $B=b^2$ | 67 | 29 | 8 |
| Adaptive filtered relations | 71 | 33 | 0 |

The larger bound also reached all three older stress controls in this discriminant family. [All 214 control rows](class-residual.csv) retain the failures. The eight misses on the 104 products were all covered by [the adaptive relation procedure](231-filtered.md). Conversely the bounded two-stage procedure succeeded where the filtered procedure ran out of hits on the largest control. Both tests can be run with fixed polynomial budgets. Neither success condition is known to hold uniformly, even on the tested congruence family. A factor of a general many-prime input may require further refinement before [the averages](196-interval-masses.md) follow.
