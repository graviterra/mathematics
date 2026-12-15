# When deeper division adds an answer

Finite comparison • 15 December 2026

The [powered relation test](252-powered-saturation.md) was run on the 104 earlier products of [note 225](225-rational-lift.md), using $b=\operatorname{bitlength}(N)$ leading values at consecutive positions. Use the least odd splitting prime at discriminant $-N$ and separately at $-kN$ for the first admissible auxiliary prime of [note 236](236-auxiliary-character.md). The seed exponent is $2^{\operatorname{bitlength}(kN)+2}$, with no odd smooth multiplier.

| Across the 104 products | Original discriminant | With auxiliary prime |
|---|---:|---:|
| Columns | 4,334 | 4,334 |
| Lists with a binary dependency | 49 | 42 |
| Lists giving an order multiple by the signed rank test | 14 | 9 |
| Lists splitting by ordinary square products | 25 | 23 |
| Lists splitting with full division | 29 | 25 |

The [complete results](powered-saturation.csv) include 499 independent binary dependencies. The projected class of the half sum and the modular sign agreed on splitting for all 499. There were 124 splitting basis vectors. Across both choices of discriminant the number of distinct products resolved rose from 30 to 34. There were 54 successful lists out of 208, with 31 independently checked masses each. The two choices overlap.

Six extra lists resolved after ordinary signs failed. Four of those had an independent route to an order multiple by [note 229](229-reduced-powers.md). The following two did not.

| Product | Seed norm | Binary nullity | Signed order test | First productive division | Divisor |
|---:|---:|---:|---|---:|---:|
| 52,481,063 | 3 | 5 | No | 4 | 7,019 |
| 334,083,467 | 3 | 2 | No | 2 | 17,293 |

The negative order test here means every integer relation among the recorded $E_i$ has zero exponent sum. A different choice of generators or ideals might yield an order. In particular the seed has been included explicitly in the new lattice.

## An example with no rational coordinate axis in the relation span

On $N=67423$ the first odd seed has norm seven. At exponent $2^{19}$ the tested equivalent form of norm $256$ has middle coefficient 47. The transported modular root is $67407=-16\bmod N$. The only nonempty ordinary test on this singleton gives uniform signs. With orientations chosen by the seed and the equivalent form, its signed relation is
$$
                   8e_2-2^{19}e_7 .
$$
Neither axis belongs to its rational span. Halving once and twice still gives the identity class. The third division yields a nonprincipal involution giving 191. The other divisor is 353. Thus an order on an individual axis is not necessary for division to succeed. The example uses just one row, without claiming that earlier powers of the seed are uninformative.

In [the full small comparison](powered-singletons.csv) the three evaluations of [note 250](250-walk-controls.md) gave 36,711 addresses across 756 products, including seven positions unavailable through a nonunit. Of 378 usable fourth powers greater than one and coprime to the seed, 265 had uniform sign on the first division. A further 128 resolved on the second and 54 on the third. These 182 singleton successes covered 114 distinct inputs. Repeated appearances of the same form or its inverse count as different addresses. On the 104 larger products the analogous exploratory singleton search gave no such deeper hit at the same $b$-position budget.

[The next note](254-weighted-families.md) shows how an arbitrarily late first success on one relation can coexist with a first-level success elsewhere in the same chain.
