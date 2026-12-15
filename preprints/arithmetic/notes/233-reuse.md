# One relation can separate classes outside its support

Research derivation and controls • 15 December 2026

The first seed of [the adaptive search](231-filtered.md) alone gave 71 splits and 33 roots on the 104 products. **Keep the order multiple even when the answer was a root.** Applying it to a larger public list of classes gave 104 splits with one relation search per input. The same integer need not annihilate every class. The experiment below tests what it actually annihilates.

## The precise test

Work in the class group $G$ of [note 229](229-reduced-powers.md). From any positive integer $F$ use its odd part $f$ and a list of classes $J_0=1,J_1,\ldots,J_t$. Keep the labels through successive squarings
$$
       X_i(j)=J_i^{f2^j},\qquad 0\le j\le k=b+2.
$$
The number of distinct values never increases. If two distinct predecessors have equal squares their quotient is a nonidentity involution, immediately giving a divisor of $N$. Thus a strict drop in cardinality anywhere is a certificate. Tracking equality on the whole list can find a split even if every nonidentity entry stays away from the identity.

Write $G=G_2\times G_o$ with the second factor of odd order. The bound $|G|<4N$ kills every two-primary component by step $k$. On $G_o$ squaring is a bijection. Consequently two labels witness a drop **if and only if** the odd part of the order of $J_i/J_j$ divides $f$ and its two-primary part is nontrivial. In particular this is an exact decision test for all pairs using $k$ rounds of sorting or hashing. At each common image one need only compare with the first predecessor there.

For a seed $I$ with $I^E=1$, the final list at $F=E$ is in the image of $G_o$ under powering by the odd part of $E$. Its size is at most
$$
 [G_o:\langle I_o\rangle],
$$
since the kernel contains the odd projection of the seed. If the initial list has more distinct entries than this bound, a split is forced. No index is required to run the test. If the quotient has exponent dividing $L=\operatorname{lcm}(1,\ldots,b)$, then $F=EL$ sends every class to one by the final step. In that case a single input class of even order is sufficient.

There is also a direct extension for a signed span. For any oriented target ideal whose signed coordinate vector $w$ satisfies $dw=Vc$ with $d>0$, its $d$th power is the seed to exponent $hc$ up to rational principal content. Hence $dE$ annihilates the target. This guarantee follows from the span. The image test can succeed even without solving such a system.

## Four controlled choices of exponent

Take the odd split primes of the bounded list in note 231 plus identity. Use only the first odd seed to obtain $E$. In the table, an individual split means at least one nonidentity starting value reached identity. Pair splits also count mergers away from identity. The collapse column counts final lists with just the identity. The fourth column counts all non-identity **labels by index** ending at identity, excluding index zero, out of 4,287.

| $F$ | Inputs with individual split | Inputs with any split | Labels ending at identity | Fully collapsed lists |
|---|---:|---:|---:|---:|
| $1$ | 2 | 10 | 19 | 1 |
| $L$ | 11 | 31 | 215 | 9 |
| $E$ | 104 | 104 | 3,866 | 92 |
| $EL$ | 104 | 104 | 4,287 | 104 |

The comparison separates two effects. Pairing helps the two generic exponents. With the learned exponent, individual returns already handled this set. The relation from a seed that gave only a modular square root was useful on all 33 such inputs. For example at $N=2805239$ the first four seeds all returned roots. The exponent obtained at three separated the class at 19 and gave 1549. At $N=146087$ the unit exponent produced a pair collision without an individual return.

The [full results](class-reuse.csv) also include the three stress controls. The generic exponents gave no splits there. Both learned exponents worked at 63 and 72 bits. At 111 bits the filtered search supplied no $E$, so those rows are absent. [Note 234](234-first-relation.md) treats that missing case separately. Every terminal class was checked by PARI powering. All 253 successful mass digests in the table match earlier independent records. A preliminary run accidentally reused the field modulus variable for the right index of a collision. The corrected run kept all class data and divisors unchanged and replaced 235 mass digests. Only the corrected data are archived.

**Limitation.** A known multiple for one class can leave an odd image of large order, or the supplied list can lack useful two-primary variation. The complete collapse for $EL$ was measured on these lists. It does not prove a group-wide exponent bound. This remains a conditional route to the [averages](196-interval-masses.md).
