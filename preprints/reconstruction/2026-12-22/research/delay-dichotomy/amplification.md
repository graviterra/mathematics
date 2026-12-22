# From one short word to arbitrarily large gaps

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Let $N_i$ count the positions positive on row $i$. Since at most one row owns any position, $\sum_i N_i≤|w|$. Prices $c_i$ and thresholds $r_i$ are nonnegative integers. All original short-word constraints remain in force. A priced violation is a legal word with all scores strictly above $r_i$ and hit cost $S=\sum_i c_iN_i$ strictly below the cost of every order with inputs $1+r_i$.

## Encoding the prices

First suppose $r=0$. Put $T=S+1$ and let $K≥T$. Add [one vertex](TetraStereo/Replication/SplitApex.lean) adjacent to the old vertices with weights $Kc_i$. Keep every old edge. On the new row each old probe positive at $i$ loses $Kc_i$ and all other probes give zero. Add one new probe scoring one on the new row and zero elsewhere. The old word plus $1+KS$ copies of this new probe wins, with length $|w|+1+KS$.

A joint win on the new row and row $i$ requires an old hit at $i$ and at least $Kc_i+1$ new probes. Thus the new short-word rules hold, including for arbitrary repetitions. Old pairs retain their rules by deleting the new probes. [Table proof](TetraStereo/Replication/SplitTable.lean)

Every order costs at least $KT$.

* If the new vertex follows all positively priced vertices, its own count includes $K$ times at least the priced cost of the restricted order, hence at least $KT$.
* If it precedes them all, reverse the order. [Reversal preserves the total](TetraStereo/Replication/SplitReverse.lean) for symmetric edge weights.
* Otherwise a positively priced vertex lies on each side. A two-edge path through the new vertex contributes at least $K^2≥KT$.

The [order proof](TetraStereo/Replication/SplitLift.lean) allows zero prices and arbitrary injective rankings. For any prescribed $L$, choose $K=S+|w|+L+2$. Every order costs strictly more than the new winning length plus $L$.

## Encoding the demands

Now allow $r_i≥0$ and use the full recurrence $x_i=1+r_i+\sum_{f(j)<f(i)}q_{ij}x_j$. Put $T=S+1$ for the original priced violation. First add a source with edge weights $r_i$ and price $T$. Give it one new probe scoring one there and $-r_i$ on row $i$. All old probes score zero at the source. Its single occurrence makes the new word an ordinary strict win without changing any old hit count. A joint win on the source and $i$ needs at least one fresh probe and more than $r_i$ old positions, by the unit cap.

The new hit cost is $T+S$. Every priced order costs at least $2T$. If the source precedes all its positive-weight neighbors, its contribution to each old count supplies the required input, and the old rows cost at least $T$ together. The source itself costs at least $T$. In any other order it has count at least two, and pays $2T$ alone.

Since $T+S<2T$, the first construction now applies. [demand_amplification](TetraStereo/Replication/SplitAmplify.lean) proves that arbitrarily large gaps occur on the two fixed enlarged index types.

## Closing the equivalence

An exact lower bound implies bounded gaps with error zero. A bound for each pair of finite types rules out every priced violation by the constructions above. Taking prices one and thresholds zero in the priced assertion recovers the exact lower bound since $\sum_iN_i≤|w|$.

For an ordinary counterexample there is an even more specific conclusion. For every $K≥2(|w|+1)$ add **one** rival with all incident weights equal to $K$. The new word is shorter than every order by at least $\lfloor K/2\rfloor$. See [cone_amplification and gap_dichotomy](TetraStereo/Replication/SplitDichotomy.lean).

The gap statement varies the weights. It does not claim unbounded error for a single fixed weighted graph. A violation of either assertion remains to be found.

[Overview](README.md) · [Counting proofs](bounds.md)
