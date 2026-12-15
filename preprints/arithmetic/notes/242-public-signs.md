# A public row before the dependency search

Research derivation and checks • 15 December 2026

The [carry identity](241-carry.md) at modulus two uses only the Jacobi bit $J(a)=[(a/N)=-1]$. For $q_j=t_j^2\prod_i d_i^{E_{ij}}$ represented by the gcd basis,
$$
      c_j=J(x_j)-J(t_j)-\frac12\sum_i E_{ij}J(d_i)\pmod2.
$$
The sum is even on each individual column. It is important to halve the **integer** sum before reducing. One can read a nonzero Jacobi bit on a square relation by the rank of this additional row. This needs neither the factors of $N$ nor prime factorizations of the columns. The gcd procedure can keep $E_{ij}$ binary, with $t_j$ the exact positive square root of the discarded part.

For $N\equiv1\bmod4$ the Jacobi bit is zero on both global signs. Its value on a mixed sign is the parity of the negatively signed prime-power factors whose underlying prime is three modulo four with odd multiplicity. For two distinct primes both three modulo four this is precisely the split test. When both are one modulo four the character is identically zero on the signs. At $N\equiv3\bmod4$ it distinguishes the two global signs themselves and is not a test for relative sign disagreement.

| Input bits | Public basis decisions | Splitting | Jacobi bit one |
|---:|---:|---:|---:|
| 96 | 5,005 | 2,502 | 0 |
| 104 | 2,572 | 1,277 | 0 |
| 111 | 454 | 222 | Inapplicable |
| 120 | 1,282 | 639 | 639 |
| 127 | 491 | 260 | 0 |

The [public table](pooled-public.csv) used the direct basis procedure for the full set of decisions. Wherever the Jacobi bit was tested, it was calculated for individual columns and XORed across the basis. Every bit matched a separate Jacobi evaluation on the resulting root ratio. At 120 bits this is enough to certify a split from a rank increment, and then one can extract just one productive kernel vector. At 104 bits [quartic reciprocity](245-quartic.md) gives a different answer.

This calculation changes what must be measured for a supplied list. It still needs useful dependence and sign variation in that list. Neither the tiny public Jacobi table nor a formal sign row produces those columns by itself.
