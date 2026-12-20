# An ordinary limit for every finite alphabet

Start from [the binary model](Construction.md). First allow arbitrary partitions on binary supports. The [selector proof](../automatic-median/Proof.md) uses powers of two. In the [median argument](../threshold/Median.md) take dyadic mismatch probabilities and $D=2$. The auxiliary event sizes, digit swaps, hidden copies, divisors and rounded tables then all live on binary supports. The [extension proof](../threshold/Extension.md) applies inside this category. It preserves the original ranks and gives, for arbitrary positive partitions on binary supports,
$$
 d(P,Q)^2\le 2 V(P,Q),\qquad V(P,Q)=H(P\mid Q)+H(Q\mid P).
$$
Even though that proof uses an ultralimit for existence, its finite construction ranks are ordinary limits of the equal-bin construction by Section 5 of that proof. Only those ranks will be used.

## 1. Code the alphabets separately

At $n=2^k$ use $b_D(n)=\lceil n\log_2 D\rceil+\lceil\sqrt n\rceil$ bits per coordinate of size $D$. Map the largest initial rectangle of full copies of $[D]^n$ in the bit strings to those words in order, forgetting the copy number. Map the remainder to the first word. On a fixed product support the good rectangle maps uniformly to the true word set. The exceptional fraction is at most $|I|2^{-\sqrt n}$. The excess bits above the word entropy are $O_I(\sqrt n)$.

Pull each partition of a path back from its $n$-fold product. Drop the hidden detail at the earliest loss time or zero, whichever is earlier. That is, use the discrete partition of the coding bits up to and including that time. Divide all times by $\sqrt n$. Use literal zero for the zero path.

Conditional on the full word, the hidden detail has entropy $O_I(\sqrt n)$. Indeed conditioning on the exceptional indicator bounds the discrepancy in the entropy of any word observation by $h_2(\delta)+\delta n\log_2|\Omega_I|$, where $\delta$ is the exceptional probability. Apply this to the full word and subtract from the bit count.

## 2. Compare codes at every threshold

Use equal-sized bit blocks, padding shorter blocks by zero-time bits. On two good rectangles mapping onto the same words, match the smaller number of preimages of each word, with the required word permutation if needed. Extend to a permutation on the remaining strings. The bad fraction is bounded by the sum of the exceptional fractions. At every level of a fixed finite diagram the visible observations agree outside that fraction. Their variation is at most twice the preceding entropy-error bound with this new fraction, by conditioning on disagreement.

Appending or removing hidden detail or padding adds $O(\sqrt n)$ to variation provided the padding is $O(\sqrt n)$. This includes comparing a product code with the code of a product, and changing support by zero-time coordinates. For the latter comparison both descriptions keep each spectator's visible word before zero, and forget it afterwards. At early negative times one must count the retained hidden detail too. Whenever hidden detail is retained on a block, the visible observation still gives its entire word there. The extra cost is therefore bounded by the conditional entropy of its bits given the word.

By the variation bound and signed decomposition on the common time list the flag distance after scaling is $O(n^{-1/4})$. Indeed the initial discrete contributions agree and each subsequent positive level contributes at most its duration times $\sqrt{2V}/\sqrt n$ by midpoint contraction. Use the [same argument on a general chain](../threshold/Extension.md#2-code-an-entire-chain-in-one-order). The normalized entropy levels converge to the true levels by the entropy estimate. Thus variances converge to the entropy-weighted sums of squared loss times. For a path of nonzero limiting variance, the rank distance of the cuts at $a$ is bounded by
$$
 \Pr(|X-a|\le\epsilon)+d^2/\epsilon^2=O(n^{-1/6})
$$
with $\epsilon=n^{-1/6}$, by the two-flag law and the Gaussian density bound. Here $X$ is the first reading. Constants may depend on the fixed diagram. For zero paths always use literal zero.

## 3. Why the sequence converges

Compare one $2n$ code with two independent $n$ codes of the entire diagram at weight $1/\sqrt2$. Their words agree by concatenation after matching outside the exceptional fraction and their lengths differ by $O(\sqrt n)$ bits per coordinate. A single matching works simultaneously for every column. Binary replication preserves the ranks of the doubled diagram exactly, by (O7) and [column elimination](../threshold/Extension.md#5-preservation-and-uniqueness). A term involving several supports can first be read on their union at the same cost.

Each elementary rank operation is nonexpanding in one argument, so cut errors add over the finitely many occurrences. Consequently, for each fixed term, the absolute differences between consecutive ranks are bounded by $C2^{-k/6}$ for all sufficiently large $k$. **Take the ordinary limit.** The tail is bounded by $C2^{-k/6}/(1-2^{-1/6})$. This estimates the coding step only. It gives no stopping time for the initial rank search.

## 4. Check the laws

For (O1) match one common support with its permuted word diagram. For (O2) handle any zero member by the literal zero cuts and the marginal law. For two nonzero paths choose one support, one pullback and one common initial drop before all losses. The normalized entropy levels converge to those of the original chain. For (O3) pair laws are Gaussian at every stage, and any subsequential covariance limit yields the prescribed limiting tails. Marginals give left continuity, endpoint limits and finite second moment.

For (O7) match each source block with each required copy by the word bijection. Pad the members of a given family of copies to equal sizes. The replication datum respects the block and its complement, so the same bijection works for all columns. The relevant block sizes in outcomes coincide, hence padding costs only $O(\sqrt n)$ bits. Apply binary replication on those blocks and compare with the target codes. Only finitely many fixed scaling factors occur. A zero disjoint sum has all contributions zero.

For (A2) choose individual codes on disjoint inputs. Every box rank is exactly a product in the binary model before taking the limit. This gives the product in the limit. The [metric argument](../absolute-independence/REDUCTION.md) now supplies (O4)–(O6). Use the [rank realization](Selection.md#4-actual-rational-subspaces) once more, now for terms in the limiting cuts. Restrict to the metric closure generated by uniform paths for the requested model, or retain all paths for the full version. This gives (A3). Exact independence continues by continuity on the respective disjoint closures.
