# How often does an unfiltered list become dependent?

Finite comparison • 15 December 2026

Take the first odd seed of [note 231](231-filtered.md) on each of the 104 products. Stop at the first dependence or after $b$ columns. Both schedules of [note 230](230-volume.md) use only the [oriented gcd refinement](229-reduced-powers.md). The adaptive schedule recomputes the two compressed Gram determinants. The fixed schedule starts at exponent one with spacing $\operatorname{bitlength}(b^b)$ in the binary exponent.

| Across 104 inputs | Adaptive | Fixed |
|---|---:|---:|
| Columns | 3,879 | 3,712 |
| Generation squarings | 22,821 | 1,040,837 |
| Dependencies | 34 | 42 |
| Proper divisors | 20 | 25 |
| Modular roots | 14 | 17 |
| Still independent at cap | 70 | 62 |

In the [complete comparison](class-unfiltered.csv) every dependence returned a nonzero order multiple. PARI checked the powers and the multiples. The searches visited different representatives. The method using fewer squarings also found fewer relations. No general claim of higher yield follows. The principal obstacle here is the number of distinct valuation directions, even after allowing common composite bases to remain unfactored.
