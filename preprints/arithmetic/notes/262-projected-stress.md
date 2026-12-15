# Fixed eight-start schedules on the twelve earlier stress products

Finite comparison • 15 December 2026

Apply the eight-start method of [note 261](261-projected-walks.md) to the nine earlier stress products and three products of [note 246](246-fresh.md). For each choose the highest score of [note 249](249-concentrated.md) among the first twelve admissible auxiliary primes and also multiplier one when possible. Use the first odd splitting prime rule only in generating that candidate list. The actual starting classes use the common 52-bit prime pool of [the replay](REPLAY.md). No class order search precedes the walk. These are finite heuristics. The paired-field theorem does not guarantee this particular scoring or sampling procedure.

For each product use the same eight starts at successive position budgets $b^2,4b^2,16b^2$, stopping at the first successful budget. Rebuild the matrix for each prefix. The [data](projected-stress.csv) include the unsuccessful prefixes.

| Budget | Products tried | Splits | Rank zero | Rank eight |
|---|---:|---:|---:|---:|
| $b^2$ | 12 | 4 | 8 | 4 |
| $4b^2$ | 8 | 5 | 3 | 5 |
| $16b^2$ | 3 | 3 | 0 | 3 |

Of the eleven rank-zero prefixes nine had zero kernel. The other two had nullities two and one. No intermediate projected ranks appeared at the recorded budgets. This observation is sensitive to the coarse steps between budgets. It does not indicate a proven sharp transition.

At 136 bits the successful run used multiplier one, 295,936 positions and 887,808 values. The kernel had dimension 1,200 and projected rank eight. Kernel basis vector three gave a 1,097-term splitting product. The earlier [multiplier-101 experiment](249-concentrated.md) used 406,901 positions and a 1,273-term witness. The comparison changes more than one parameter and the current search also tested earlier budgets. It cannot isolate an effect from the number of starts.

The twelve successful factor pairs gave 372 checked masses. All twelve products were already resolved by earlier methods. These runs test the change of route and the projection diagnostic. They supply no polynomial lower bound on the frequency of a positive rank at greater widths.
