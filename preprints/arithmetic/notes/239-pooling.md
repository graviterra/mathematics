# Pooling only the searches that failed

Finite experiment • 15 December 2026

This test reuses the nine products from [note 217](217-convergents.md) and the twelve auxiliary primes per input of [note 236](236-auxiliary-character.md). Of 108 attempts, 18 had already found a residual order in range. **All 18 successful tables were excluded.** The other 90 supplied 1,866,946 nonzero-index table positions. Each supplied its leading coefficient and the modular square root from [note 237](237-failed-roots.md). No order multiple or hidden prime was used to select or combine the rows.

| Input bits | Failed tables | Positions | Kernel dimension | Minimum tables for a split | Terms in saved example |
|---:|---:|---:|---:|---:|---:|
| 63 | 4 | 31,748 | 5,120 | 1 | 28 |
| 72 | 9 | 93,303 | 12,896 | 1 | 66 |
| 79 | 8 | 99,848 | 6,592 | 1 | 75 |
| 87 | 10 | 151,370 | 8,363 | 1 | 117 |
| 96 | 11 | 202,741 | 5,005 | 2 | 248 |
| 104 | 12 | 259,572 | 2,572 | 4 | 336 |
| 111 | 12 | 295,692 | 454 | 9 | 598 |
| 120 | 12 | 345,588 | 0 | None | 0 |
| 127 | 12 | 387,084 | 0 | None | 0 |

The first four minima follow immediately from a single-table witness. The other nonzero minima use the [restriction theorem](238-restricted-signs.md). The 96-bit case had nine individual tables with some dependency, yet no single one could split. Twelve pairs were productive. At 104 bits, 210 triples had dependencies and none could split. Thirteen four-table subsets worked. At 111 bits, 486 eight-table subsets had dependencies and none could split. Exactly 23 of 220 nine-table subsets worked. The first lexicographic successful subset used $13,29,37,53,61,73,89,101,113$.

For the last two inputs every row was eliminated by the private-prime sieve, a proof of an empty parity kernel for these columns. [Using other values of the same forms](240-companions.md) changes that result.

The [leading table](pooled-leading.csv) includes deletion rounds, kernel dimensions and the public sign audit. An exact count of splitting basis vectors was not taken for the first four or the empty kernels. The [public replay](pooled-public.csv) and [independent character audit](pooled-ranks.csv) agree on the last three nonempty minima. The selected witnesses minimize the number of tables. No claim is made that they minimize the number of terms. The inputs are existing controls and the trials were adaptive. The shape of the minima does not establish an asymptotic growth law.
