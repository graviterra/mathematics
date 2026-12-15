# A second coefficient and a diagonal on the same tables

Finite experiment • 15 December 2026

Both remaining [leading-coefficient lists](239-pooling.md) had zero kernel. For a reduced form $(f,m,d)$ we now include the first two or three of
$$
          f,\quad d,\quad f+d-|m|.
$$
They are the values on $(1,0),(0,1)$ and $(1,-\operatorname{sgn}m)$. Their modular roots follow from the **same** two coefficients in [note 237](237-failed-roots.md). We did not add any discriminant, seed or exponent index. We did add many integer columns and corresponding elimination work.

| Input bits | Values per form | Columns | After deletions | Kernel dimension | First split at basis vector |
|---:|---:|---:|---:|---:|---:|
| 120 | 1 | 345,588 | 0 | 0 | None |
| 120 | 2 | 691,176 | 6,752 | 1,282 | 3 |
| 127 | 1 | 387,084 | 0 | 0 | None |
| 127 | 2 | 774,168 | 0 | 0 | None |
| 127 | 3 | 1,161,252 | 5,442 | 491 | 3 |

In the [first-hit comparison](pooled-companions.csv) the witnesses used 9 and 11 tables and 981 and 1,738 terms respectively. The 127-bit witness contained 490 diagonal terms. The zero kernel at two values proves some diagonal is necessary in the three-value list.

The [exhaustive restriction calculation](pooled-ranks.csv) tightened these upper bounds. At 120 bits **one** of the 792 seven-table subsets was productive, using $7,23,79,103,127,151,239$. At 127 bits **six** of the 66 ten-table subsets were productive. The first used $7,11,23,47,59,79,131,139,179,191$. Every smaller subset failed on the respective lists. The [public calculation](pooled-public.csv) gives the same minima. The saved examples use 858 and 1,554 terms. On the last product the two examples returned complementary factors.

## Direct verification of all nine answers

[The certificate table](pooled-certificates.csv) records one split per input and [the term list](pooled-terms.csv) gives all 3,880 entries. For each prime width, take the product of value and check it is a perfect square. Call its positive square root modulo $N$ the integer $y$. Take the product of root modulo $N$ as $x$ and check each individual square congruence. Then check the reported $g=\gcd(x-y,N)$ is proper. This verifies the split without trusting any class-group computation. To verify provenance, the earlier failed-table parameters, index and point recover every term as in the [replay instructions](REPLAY.md).

The factors supplied all 279 masses of [note 196](196-interval-masses.md), in agreement with the earlier continued-fraction results. The new observation is that the discarded tables suffice with a very small number of evaluations per form on this fixed sample. Generating and eliminating all the columns still costs work. There is no universal success guarantee for any of the three point sets, and no claimed speed record.
